"""T5b. Diagnóstico de la diferencia entre T5 y T2 en OLMo-2 con capa fija (regla_T5b_diagnostico_olmo.md,
SHA-256 5674acbd…, aprobada el 24 nov 2026). No modifica ningún archivo existente.

  1. Comparación por fila de los puntajes de T5 y T2 en OLMo-2, y de los pliegues externos de las dos
     implementaciones en las 5 semillas.
  2. T5 en los cuatro modelos con el ajuste de la referencia llevado a convergencia: lbfgs, tol 1e-10,
     max_iter 100000, activaciones en float64. `probe_referencia.lr` se sustituye dentro de cada proceso.
  3. Solo si los pliegues no coinciden: la referencia sin cambios con las filas en el orden del agente (por id),
     que da sus mismas particiones, en OLMo-2.

Uso (desde la raíz de Proyecto Godel):
  nice -n 10 biblioteca/.venv/bin/python -I probes/encargo_2026-11-23/t5b/diagnostico.py
"""
import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_v, "1")

import hashlib
import importlib.util
import json
import sys
import time
import warnings
from concurrent.futures import ProcessPoolExecutor

import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
ENCARGO = os.path.dirname(AQUI)
PROBES = os.path.dirname(ENCARGO)
for _p in ("nivel_b", "referencia", "sin_pregunta"):
    sys.path.insert(0, os.path.join(PROBES, _p))
import analizar_pares as AP  # noqa: E402
import probe_referencia as R  # noqa: E402
import analisis_s2_s3 as S  # noqa: E402

REGLA = os.path.join(ENCARGO, "regla_T5b_diagnostico_olmo.md")
MARCA = os.path.join(ENCARGO, "APROBADO_regla_T5b")
T2DIR = os.path.join(PROBES, "nivel_b", "segunda_implementacion_2026-11-23")
MODELOS = ("qwen3_4b", "olmo2_7b", "llama31_8b", "gemma3_4b")
VARS = (("completo", "full"), ("solo_lean", "lean_only"))


def exigir_marca():
    sha = hashlib.sha256(open(REGLA, "rb").read()).hexdigest()
    if not os.path.exists(MARCA) or sha not in open(MARCA, encoding="utf-8").read():
        sys.exit("Falta APROBADO_regla_T5b con el SHA-256 de la regla tal como está. No corro.")


def agente():
    spec = importlib.util.spec_from_file_location("nivel_b_segunda", os.path.join(T2DIR, "nivel_b_segunda.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def datos(nombre, orden_por_id=False):
    """datos_b de la referencia; con orden_por_id, las filas (y los pares) reordenados por id como el agente."""
    carpeta = os.path.join(PROBES, "activaciones", "nivel_b_" + nombre)
    d = S.datos_b(carpeta)
    if orden_por_id:
        o = np.argsort(d["sel"], kind="stable")
        inv = np.empty_like(o)
        inv[o] = np.arange(len(o))
        d = dict(d, sel=d["sel"][o], y=d["y"][o], g=d["g"][o], pares=inv[d["pares"]])
    return carpeta, d


def lr_convergido():
    from sklearn.linear_model import LogisticRegression
    return LogisticRegression(C=R.C, solver="lbfgs", tol=1e-10, max_iter=100000)


def panel(nombre, convergido, orden_por_id=False):
    """Una condición completa de T5 (capa fija, full y lean_only) en un proceso aparte."""
    from sklearn.exceptions import ConvergenceWarning
    if convergido:
        R.lr = lr_convergido
    carpeta, d = datos(nombre, orden_por_id)
    out, avisos, P = {}, 0, {}
    t0 = time.time()
    for v, clave in VARS:
        X = R.acts(carpeta, v, "media_lean", d["sel"])
        k = (2 * (X.shape[1] - 1)) // 3
        X = np.ascontiguousarray(X[:, [k]], dtype=np.float64 if convergido else np.float32)
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter("always", ConvergenceWarning)
            res = R.correr_condicion(X, d["y"], d["g"], R.SEMILLAS, 1)
        avisos += sum(issubclass(x.category, ConvergenceWarning) for x in w)
        P[clave] = R.puntajes(res, len(d["y"]))[0]
    b = AP.boot_p([P["full"], P["lean_only"]], d["pares"], d["gp"])
    out = {"capa": int(k), "full": list(b[0]), "lean_only": list(b[1]), "delta": list(b[2]),
           "avisos_no_convergencia": int(avisos), "ajustes": 2 * 25 * 6, "segundos": round(time.time() - t0, 1)}
    np.savez(os.path.join(AQUI, f"puntajes_{nombre}_{'convergido' if convergido else 'orden_id'}.npz"),
             fila_activaciones=d["sel"], **P)
    return nombre, out


def paso1(A2):
    """Puntajes por fila (T5 frente a T2) y pliegues externos de las dos implementaciones, en OLMo-2."""
    from scipy.stats import spearmanr
    t5 = np.load(os.path.join(ENCARGO, "t5", "puntajes_olmo2_7b.npz"))
    t2 = np.load(os.path.join(T2DIR, "puntajes_olmo2_7b_ii.npz"))
    pos2 = {int(i): j for j, i in enumerate(t2["id_fila"])}
    j2 = np.array([pos2[int(i)] for i in t5["fila_activaciones"]])
    out = {"filas_emparejadas": int(len(j2)),
           "etiquetas_iguales": bool((t5["y"] == t2["etiqueta"][j2]).all())}
    for a, b in (("full_media_fija", "full"), ("lean_media_fija", "lean_only")):
        x, z = t5[a], t2[b][j2]
        dif = np.abs(x - z)
        out[b] = {"spearman": float(spearmanr(x, z)[0]), "dif_abs_max": float(dif.max()),
                  "dif_abs_mediana": float(np.median(dif))}
    # pliegues: referencia en su orden; agente con su propio código y su orden (por id)
    _, d = datos("olmo2_7b")
    D = A2.cargar_filas()
    coinciden = []
    for s in R.SEMILLAS:
        ref = {frozenset(d["sel"][te].tolist()) for _, te in R.particiones(d["y"], d["g"], s)}
        ag = {frozenset(D["ids"][te].tolist()) for _, te, _ in A2.particiones(D["y"], D["archivo"], s)}
        coinciden.append(ref == ag)
    out["pliegues_externos_coinciden_por_semilla"] = coinciden
    return out


def main():
    exigir_marca()
    t0 = time.time()
    A2 = agente()
    res = {"regla_sha256": hashlib.sha256(open(REGLA, "rb").read()).hexdigest()}
    res["paso1"] = paso1(A2)
    print("Paso 1:", json.dumps(res["paso1"], ensure_ascii=False), flush=True)

    with ProcessPoolExecutor(2) as ex:
        hechos = list(ex.map(panel, MODELOS, [True] * 4))
    res["paso2_convergido"] = dict(hechos)
    for m, o in hechos:
        print(f"Paso 2 {m}: full {o['full'][0]:.4f} lean {o['lean_only'][0]:.4f} delta {o['delta'][0]:.4f} "
              f"avisos {o['avisos_no_convergencia']} ({o['segundos']} s)", flush=True)

    if not all(res["paso1"]["pliegues_externos_coinciden_por_semilla"]):
        res["paso3_orden_id"] = dict([panel("olmo2_7b", False, True)])
        print("Paso 3:", json.dumps(res["paso3_orden_id"]), flush=True)
    else:
        res["paso3_orden_id"] = "no se corre: los pliegues coinciden"

    t5 = json.load(open(os.path.join(ENCARGO, "t5", "resultados.json"), encoding="utf-8"))["resultados"]
    t2 = json.load(open(os.path.join(T2DIR, "resultados.json"), encoding="utf-8"))["modelos"]
    tabla = []
    for m in MODELOS:
        for a, b in (("full", "auroc_full"), ("lean_only", "auroc_lean_only"), ("delta", "delta")):
            tabla.append({"modelo": m, "cifra": a, "t5": t5[m]["principal"]["panel"][a][0],
                          "convergido": res["paso2_convergido"][m][a][0], "t2": t2[m]["lectura_ii"][b]})
    res["tabla"] = tabla
    res["segundos"] = round(time.time() - t0, 1)
    json.dump(res, open(os.path.join(AQUI, "resultados.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print("\nmodelo, cifra, T5, convergido, T2")
    for f in tabla:
        print(f"  {f['modelo']:<11} {f['cifra']:<9} {f['t5']:.4f} {f['convergido']:.4f} {f['t2']:.4f}")


if __name__ == "__main__":
    main()
