"""Nivel B, segunda implementación independiente (23 nov 2026).

Sondas lineales sobre los 377 pares mínimos del lote principal, en cuatro modelos.

Lectura (i):  posición `ultimo`, capa elegida por CV anidada (criterio: AUROC interna).
Lectura (ii): posición `media_lean`, capa fija floor(2L/3).
En ambas: 5 particiones agrupadas por archivo fuente y estratificadas por etiqueta,
semillas 0-4; la puntuación de una fila es la media de sus probabilidades out-of-fold
sobre las semillas. Estadístico: AUROC pareada (por par, 1/0.5/0; media por origen;
media sobre orígenes), para `completo` (full) y `solo_lean` (lean_only), y
Delta = full - lean_only, con IC 95 % por bootstrap de orígenes (2000 remuestreos).

Uso:
    python nivel_b_segunda.py --salida DIR [--semillas 0 1 2 3 4] [--capas-max N]
                              [--modelos qwen3_4b ...] [--procesos 4] [--hilos 2]
"""

import argparse
import json
import os
import sys
import time

# Hilos de BLAS: hay que fijarlos antes de importar numpy.
_HILOS = "2"
for _i, _a in enumerate(sys.argv):
    if _a == "--hilos" and _i + 1 < len(sys.argv):
        _HILOS = sys.argv[_i + 1]
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = _HILOS

import multiprocessing as mp  # noqa: E402

import numpy as np  # noqa: E402
from sklearn.linear_model import LogisticRegression  # noqa: E402
from sklearn.metrics import roc_auc_score  # noqa: E402
from sklearn.model_selection import StratifiedGroupKFold  # noqa: E402
from sklearn.preprocessing import StandardScaler  # noqa: E402

RAIZ = "/Users/cmorregof/Personal/Proyecto Godel/probes"
INDICE = f"{RAIZ}/nivel_b/datos/pares_indice_principal.jsonl"
ACTS = f"{RAIZ}/activaciones/nivel_b_{{modelo}}"
MODELOS = ["qwen3_4b", "olmo2_7b", "llama31_8b", "gemma3_4b"]
VARIANTES = {"full": "completo", "lean_only": "solo_lean"}
N_PLIEGUES = 5
N_BOOT = 2000
SEMILLA_BOOT = 0
C_REG = 1.0


# ---------------------------------------------------------------- datos

def cargar_filas():
    """Filas de entrenamiento: los dos miembros de cada par (sin los originales)."""
    filas = [json.loads(l) for l in open(INDICE)]
    filas = [f for f in filas if f["rol"] in ("fiel", "infiel")]
    filas.sort(key=lambda f: f["id"])
    ids = np.array([f["id"] for f in filas])
    y = np.array([1 if f["rol"] == "fiel" else 0 for f in filas])
    archivo = np.array([f["archivo"] for f in filas])
    origen = np.array([f["id_origen"] for f in filas])
    par = np.array([f["par"] for f in filas])
    candidato = np.array([f["id_candidato"] for f in filas])

    # Comprobaciones del encargo: 754 filas, 377 pares, 256 orígenes, 189 archivos.
    n_pares = len(set(par.tolist()))
    assert len(filas) == 754, len(filas)
    assert n_pares == 377, n_pares
    assert len(set(origen.tolist())) == 256
    assert len(set(archivo.tolist())) == 189
    assert len(set(ids.tolist())) == 754
    # Cada par: un fiel y un infiel, mismo origen, mismo archivo.
    for p in set(par.tolist()):
        m = par == p
        assert sorted(y[m].tolist()) == [0, 1]
        assert len(set(origen[m])) == 1 and len(set(archivo[m])) == 1
    # Cada origen vive en un solo archivo.
    for o in set(origen.tolist()):
        assert len(set(archivo[origen == o])) == 1
    return dict(ids=ids, y=y, archivo=archivo, origen=origen, par=par, candidato=candidato)


def comprobar_manifiesto(modelo, D):
    """El índice `id` es la fila del manifiesto y de los .npy; lo verifica."""
    man = [json.loads(l) for l in open(f"{ACTS.format(modelo=modelo)}/manifiesto.jsonl")]
    for i, r in enumerate(man):
        assert r["idx"] == i and r["id"] == i
    for k, i in enumerate(D["ids"]):
        r = man[i]
        rol = r["source"].split("|")[2]
        assert rol == ("fiel" if D["y"][k] == 1 else "infiel"), (modelo, i)
        assert r["etiqueta"] == D["y"][k]
        for v in VARIANTES.values():
            assert not r[f"truncado_{v}"]


def capas_del_modelo(modelo):
    meta = json.load(open(f"{ACTS.format(modelo=modelo)}/meta.json"))
    L = meta["n_capas_mas_embeddings"] - 1  # bloques del transformer
    return L, meta["d_modelo"]


def cargar_acts(modelo, variante, posicion, capas, ids):
    """Devuelve float32 (n_filas, n_capas, d) para las filas y capas pedidas."""
    ruta = f"{ACTS.format(modelo=modelo)}/acts_{variante}_{posicion}.npy"
    A = np.load(ruta, mmap_mode="r")
    L, d = capas_del_modelo(modelo)
    assert A.shape == (1086, L + 1, d), (ruta, A.shape)
    X = np.asarray(A[ids], dtype=np.float32)[:, capas, :]
    assert np.isfinite(X).all()
    return X


# ---------------------------------------------------------------- particiones

def particiones(y, grupos, semilla):
    """Pliegues externos y, dentro de cada entrenamiento externo, pliegues internos.

    Todos agrupados por archivo fuente y estratificados por etiqueta. Dependen solo de
    (y, grupos, semilla), así que son idénticos entre variantes y entre modelos.
    """
    externa = StratifiedGroupKFold(n_splits=N_PLIEGUES, shuffle=True, random_state=semilla)
    salida = []
    idx = np.arange(len(y))
    for tr, te in externa.split(idx, y, grupos):
        interna = StratifiedGroupKFold(n_splits=N_PLIEGUES, shuffle=True, random_state=semilla)
        internos = [(tr[a], tr[b]) for a, b in interna.split(tr, y[tr], grupos[tr])]
        salida.append((tr, te, internos))
    return salida


# ---------------------------------------------------------------- sonda

def ajustar(Xtr, ytr):
    """StandardScaler (solo entrenamiento) + regresión logística L2 con C = 1.

    Como n < d, la solución w vive en el espacio de filas de Z (estandarizado). Se
    resuelve el problema equivalente en la base de ese espacio, F = U sqrt(S) con
    Z Z^T = U S U^T, y se vuelve a w = Z^T U S^{-1/2} beta. El intercepto no se
    penaliza en ninguno de los dos. Es el mismo óptimo que LogisticRegression(C=1)
    sobre Z, pero cuesta una fracción (comprobado: |diferencia| en el puntaje
    ~1e-4 frente a lbfgs con tol 1e-10, sobre puntajes de magnitud ~20).
    """
    esc = StandardScaler().fit(Xtr)
    Z = esc.transform(Xtr).astype(np.float64)
    K = Z @ Z.T
    S, U = np.linalg.eigh(K)
    keep = S > 1e-10 * S.max()
    if not keep.any():  # T2b: capa constante (embeddings en el último token): puntaje constante, como LogisticRegression sin varianza
        q = float(np.mean(ytr))
        return esc, np.zeros(Z.shape[1]), float(np.log(q / (1 - q)))
    S, U = S[keep], U[:, keep]
    F = U * np.sqrt(S)
    m = LogisticRegression(C=C_REG, solver="newton-cholesky", tol=1e-10, max_iter=500)
    m.fit(F, ytr)
    w = Z.T @ (U @ (m.coef_[0] / np.sqrt(S)))
    return esc, w, float(m.intercept_[0])


def puntuar(modelo_ajustado, X):
    esc, w, b = modelo_ajustado
    return esc.transform(X).astype(np.float64) @ w + b  # logit


def sigmoide(z):
    return 1.0 / (1.0 + np.exp(-z))


# ---------------------------------------------------------------- trabajos

def trabajo(args):
    """Un modelo x variante x lectura x semilla. Devuelve OOF por fila y capas elegidas."""
    modelo, clave_var, lectura, semilla, capas_max, carpeta = args
    destino = f"{carpeta}/parciales/{modelo}_{lectura}_{clave_var}_s{semilla}.npz"
    if os.path.exists(destino):
        return destino, 0.0
    t0 = time.time()
    D = cargar_filas()
    L, _ = capas_del_modelo(modelo)
    variante = VARIANTES[clave_var]
    if lectura == "i":
        posicion = "ultimo"
        candidatas = list(range(0, L + 1))  # T2b (b): con los embeddings
        if capas_max:  # modo de prueba: pocas capas repartidas
            candidatas = sorted(set(np.linspace(1, L, capas_max).round().astype(int).tolist()))
    else:
        posicion = "media_lean"
        candidatas = list(range(0, L + 1))  # T2b (a): capa elegida en media_lean
    X = cargar_acts(modelo, variante, posicion, candidatas, D["ids"])
    y = D["y"]
    n = len(y)
    logit_oof = np.full(n, np.nan)
    elegidas, auroc_interna = [], []
    for pl, (tr, te, internos) in enumerate(particiones(y, D["archivo"], semilla)):
        if len(candidatas) == 1:
            k = 0
            auroc_interna.append([np.nan])
        else:
            aucs = []
            for k in range(len(candidatas)):
                oof = np.full(n, np.nan)
                for itr, ite in internos:
                    oof[ite] = puntuar(ajustar(X[itr, k], y[itr]), X[ite, k])
                aucs.append(roc_auc_score(y[tr], oof[tr]))
            aucs = np.array(aucs)
            k = int(np.argmax(aucs))  # empate exacto -> primera = capa más baja
            auroc_interna.append(aucs.tolist())
        elegidas.append(candidatas[k])
        logit_oof[te] = puntuar(ajustar(X[tr, k], y[tr]), X[te, k])
    assert np.isfinite(logit_oof).all()
    os.makedirs(os.path.dirname(destino), exist_ok=True)
    np.savez(destino, logit=logit_oof, prob=sigmoide(logit_oof), ids=D["ids"],
             capas_elegidas=np.array(elegidas), candidatas=np.array(candidatas),
             auroc_interna=np.array(auroc_interna, dtype=float))
    dt = time.time() - t0
    print(f"[{time.strftime('%H:%M:%S')}] {modelo} ({lectura}) {clave_var} semilla {semilla}: "
          f"{dt:.0f} s, capas {elegidas}", flush=True)
    return destino, dt


# ---------------------------------------------------------------- estadístico

def auroc_pareada_por_origen(puntaje, D):
    """w por par (1, 0.5, 0), media dentro de cada origen. Devuelve (orígenes, valores)."""
    origenes = sorted(set(D["origen"].tolist()))
    w_par = {}
    for p in sorted(set(D["par"].tolist())):
        m = np.where(D["par"] == p)[0]
        fiel = m[D["y"][m] == 1][0]
        infiel = m[D["y"][m] == 0][0]
        a, b = puntaje[fiel], puntaje[infiel]
        w_par[p] = 1.0 if a > b else (0.5 if a == b else 0.0)
    valores = []
    for o in origenes:
        pares_o = sorted(set(D["par"][D["origen"] == o].tolist()))
        valores.append(np.mean([w_par[p] for p in pares_o]))
    n_empates = sum(1 for v in w_par.values() if v == 0.5)
    return origenes, np.array(valores), n_empates


def resumen(full, lean, D):
    orig, vf, ef = auroc_pareada_por_origen(full, D)
    orig2, vl, el = auroc_pareada_por_origen(lean, D)
    assert orig == orig2
    rng = np.random.default_rng(SEMILLA_BOOT)
    B = rng.integers(0, len(orig), size=(N_BOOT, len(orig)))
    bf, bl = vf[B].mean(1), vl[B].mean(1)
    bd = bf - bl

    def ic(x):
        lo, hi = np.percentile(x, [2.5, 97.5])
        return [round(float(lo), 4), round(float(hi), 4)]

    return {
        "auroc_full": round(float(vf.mean()), 4), "ic_full": ic(bf),
        "auroc_lean_only": round(float(vl.mean()), 4), "ic_lean_only": ic(bl),
        "delta": round(float(vf.mean() - vl.mean()), 4), "ic_delta": ic(bd),
        "pares_empatados_full": ef, "pares_empatados_lean_only": el,
        "n_origenes": len(orig),
    }


# ---------------------------------------------------------------- principal

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--salida", required=True)
    ap.add_argument("--semillas", type=int, nargs="+", default=[0, 1, 2, 3, 4])
    ap.add_argument("--capas-max", type=int, default=0, help="prueba: n.º de capas candidatas")
    ap.add_argument("--modelos", nargs="+", default=MODELOS)
    ap.add_argument("--procesos", type=int, default=4)
    ap.add_argument("--hilos", type=int, default=2)
    a = ap.parse_args()
    carpeta = os.path.abspath(a.salida)
    os.makedirs(carpeta, exist_ok=True)

    t_inicio = time.time()
    D = cargar_filas()
    for m in a.modelos:
        comprobar_manifiesto(m, D)
    print(f"Filas {len(D['y'])}, pares {len(set(D['par'].tolist()))}, orígenes "
          f"{len(set(D['origen'].tolist()))}, archivos {len(set(D['archivo'].tolist()))}", flush=True)

    # Trabajos pesados (lectura i) primero; dentro, los modelos de d = 4096 primero.
    orden = sorted(a.modelos, key=lambda m: -capas_del_modelo(m)[1])
    trabajos = [(m, v, "i", s, a.capas_max, carpeta) for m in orden for s in a.semillas for v in VARIANTES]
    trabajos += [(m, v, "ii", s, a.capas_max, carpeta) for m in orden for s in a.semillas for v in VARIANTES]
    ctx = mp.get_context("spawn")
    with ctx.Pool(a.procesos, maxtasksperchild=1) as pool:
        tiempos = list(pool.imap_unordered(trabajo, trabajos))
    t_trabajos = time.time() - t_inicio

    resultados = {"semillas": a.semillas, "capas_max_prueba": a.capas_max, "modelos": {}}
    for m in a.modelos:
        L, d = capas_del_modelo(m)
        resultados["modelos"][m] = {"L": L, "d_modelo": d, "capa_fija_ii": (2 * L) // 3}
        for lectura in ("i", "ii"):
            prob, logit, capas = {}, {}, {}
            for v in VARIANTES:
                P = [np.load(f"{carpeta}/parciales/{m}_{lectura}_{v}_s{s}.npz") for s in a.semillas]
                for z in P:
                    assert (z["ids"] == D["ids"]).all()
                prob[v] = np.mean([z["prob"] for z in P], axis=0)
                logit[v] = np.mean([z["logit"] for z in P], axis=0)
                capas[v] = {f"semilla_{s}": z["capas_elegidas"].tolist() for s, z in zip(a.semillas, P)}
            r = resumen(prob["full"], prob["lean_only"], D)
            if lectura == "i":
                r["capas_elegidas"] = capas
                r["capas_elegidas_frecuencia"] = {
                    v: {str(k): int(c) for k, c in zip(*np.unique(
                        np.concatenate([np.array(x) for x in capas[v].values()]), return_counts=True))}
                    for v in VARIANTES}
            else:
                r["capa"] = (2 * L) // 3
            resultados["modelos"][m][f"lectura_{lectura}"] = r
            np.savez(f"{carpeta}/puntajes_{m}_{lectura}.npz",
                     id_fila=D["ids"], id_candidato=D["candidato"], par=D["par"],
                     origen=D["origen"], archivo=D["archivo"], etiqueta=D["y"],
                     full=prob["full"], lean_only=prob["lean_only"],
                     full_logit_medio=logit["full"], lean_only_logit_medio=logit["lean_only"])
    resultados["segundos_totales"] = round(time.time() - t_inicio, 1)
    resultados["segundos_trabajos"] = round(t_trabajos, 1)
    resultados["segundos_cpu_suma_trabajos"] = round(sum(t for _, t in tiempos), 1)
    json.dump(resultados, open(f"{carpeta}/resultados.json", "w"), indent=1, ensure_ascii=False)
    print(json.dumps({m: {k: {kk: vv for kk, vv in v.items() if kk.startswith(("auroc", "delta", "ic"))}
                          for k, v in r.items() if k.startswith("lectura")}
                      for m, r in resultados["modelos"].items()}, indent=1), flush=True)
    print(f"Total {resultados['segundos_totales']} s", flush=True)


if __name__ == "__main__":
    main()
