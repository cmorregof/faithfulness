"""T1b. Diagnóstico de la caída de Qwen3-4B, +0.174 en T1 frente a +0.149 en S5 (regla_T1b_diagnostico_qwen.md,
SHA-256 0bc7cef1…, aprobada el 26 nov 2026). No modifica ningún archivo de S5 ni de T1.

  --paso cpu          pasos 1 a 3: análisis de S5 con las fórmulas de T1, comparación por fila de las 23
                      condiciones comunes y versiones del entorno -> t1b/cpu.json
  --paso humo         paso 4, humo de 4 pares (GPU): ganchos y (b) frente a las filas guardadas de T1
  --paso gpu          paso 4 completo (GPU), reanudable por filas -> t1b/pyes_gpu.npy
  --paso analizar_gpu paso 4, cifras -> t1b/gpu.json

Uso (desde la raíz de Proyecto Godel; PY=biblioteca/.venv/bin/python):
  nice -n 10 $PY -I probes/encargo_2026-11-23/t1b/diagnostico_qwen.py --paso cpu
  HF_HUB_OFFLINE=1 $PY -I probes/encargo_2026-11-23/t1b/diagnostico_qwen.py --paso humo
"""
import argparse
import glob
import hashlib
import json
import os
import subprocess
import sys
import time

import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
ENCARGO = os.path.dirname(AQUI)
PROBES = os.path.dirname(ENCARGO)
RAIZ = os.path.dirname(PROBES)
for _p in (os.path.join(PROBES, "intervencion"), PROBES, os.path.join(PROBES, "nivel_b"),
           os.path.join(PROBES, "referencia"), ENCARGO):
    sys.path.insert(0, _p)

REGLA = os.path.join(ENCARGO, "regla_T1b_diagnostico_qwen.md")
MARCA = os.path.join(ENCARGO, "APROBADO_regla_T1b")
NOMBRE = "qwen3_4b"
S5DIR = os.path.join(PROBES, "intervencion", "resultados_s5", NOMBRE)
T1DIR = os.path.join(ENCARGO, "control_fuerte", NOMBRE)
N_BOOT = 2000
TOL = 0.005                                     # «reproduce», sección 3 de la regla
ARTICULO = {"base": 0.838, "dm": 0.688, "caida": 0.149, "azar_media": 0.005, "azar_max": 0.068}

# índices de las 23 condiciones comunes en cada corrida
S5_IDX = [0, 1, 2] + list(range(9, 29))         # base, placebo, desp2_sonda, desp2_azar_00..19
T1_IDX = [0, 1, 2] + list(range(3, 23))         # base, placebo, desp2_dm, desp2_azar_000..019
COMUNES = ["base", "placebo", "dm"] + [f"azar_{j:02d}" for j in range(20)]


def sha(ruta):
    return hashlib.sha256(open(ruta, "rb").read()).hexdigest()


def exigir():
    if not os.path.exists(MARCA) or sha(REGLA) not in open(MARCA, encoding="utf-8").read():
        sys.exit("Falta APROBADO_regla_T1b con el SHA-256 de la regla tal como está. No corro.")


def pares_y_origenes():
    import ablacion as A
    import intercambio as S
    carpeta, indice, _ = S.rutas(NOMBRE)
    tren, sel, y, g, pares, gp = A.cargar_pares(carpeta, indice)
    return carpeta, sel, y, pares, gp


def norm(P):
    return P[..., 0] / np.maximum(P[..., 0] + P[..., 1], 1e-12)


def W_de(Sx, pares, gp):
    import analizar_pares as AP
    return np.array([AP.por_origen(AP.w_pares(s, pares), gp) for s in Sx])     # (condición, origen)


def remuestreo(m):
    return np.random.default_rng(0).integers(0, m, (N_BOOT, m))


def ic(v):
    return [round(float(x), 4) for x in np.percentile(v, [2.5, 97.5])]


# ---------------------------------------------------------------- pasos 1 a 3 (CPU)

def paso1(P5, pares, gp):
    """Fórmulas de control_fuerte.paso_analizar sobre el pyes.npy de S5."""
    W = W_de(norm(P5), pares, gp)
    auc = W.mean(1)
    idx = remuestreo(W.shape[1])
    rW = np.array([W[:, ix].mean(1) for ix in idx])
    caida = auc[0] - auc
    az = np.arange(9, 29)
    out = {"base": round(float(auc[0]), 4), "dm": round(float(auc[2]), 4),
           "caida": [round(float(caida[2]), 4), *ic(rW[:, 0] - rW[:, 2])],
           "azar_media": round(float(caida[az].mean()), 4), "azar_max": round(float(caida[az].max()), 4),
           "n_azar_iguales_o_mayores": int((caida[az] >= caida[2]).sum())}
    out["reproduce_articulo_a_3_decimales"] = all(
        round(v, 3) == ARTICULO[k] for k, v in (("base", out["base"]), ("dm", out["dm"]), ("caida", out["caida"][0]),
                                                 ("azar_media", out["azar_media"]), ("azar_max", out["azar_max"])))
    return out


def paso2(P5, P1, pares, gp):
    A5, A1 = P5[S5_IDX], P1[T1_IDX]                                   # (23, 754, 4)
    S5n, S1n = norm(A5), norm(A1)
    W5, W1 = W_de(S5n, pares, gp), W_de(S1n, pares, gp)
    auc5, auc1 = W5.mean(1), W1.mean(1)
    from scipy.stats import spearmanr
    filas = {}
    for c, n in enumerate(COMUNES):
        dp = np.abs(S1n[c] - S5n[c])
        m5, m1 = A5[c, :, 2] - A5[c, :, 3], A1[c, :, 2] - A1[c, :, 3]
        dm_ = np.abs(m1 - m5)
        filas[n] = {"auroc_s5": round(float(auc5[c]), 4), "auroc_t1": round(float(auc1[c]), 4),
                    "dif_auroc_t1_menos_s5": round(float(auc1[c] - auc5[c]), 4),
                    "pyes_dif_abs_mediana": round(float(np.median(dp)), 5), "pyes_dif_abs_max": round(float(dp.max()), 5),
                    "pyes_spearman": round(float(spearmanr(S5n[c], S1n[c])[0]), 5),
                    "margen_dif_abs_mediana": round(float(np.median(dm_)), 4), "margen_dif_abs_max": round(float(dm_.max()), 4),
                    "margen_spearman": round(float(spearmanr(m5, m1)[0]), 5)}
    absdif = np.abs(auc1 - auc5)
    orden = np.argsort(-absdif, kind="stable")
    otros = absdif[np.arange(23) != 2]
    # movimiento del margen del placebo frente a la base, en cada corrida
    mov = lambda A: float(np.abs((A[1, :, 2] - A[1, :, 3]) - (A[0, :, 2] - A[0, :, 3])).mean())
    # por origen: contribución a la caída (base menos dirección), T1 menos S5
    d_o = (W1[0] - W1[2]) - (W5[0] - W5[2])
    top = np.argsort(-d_o, kind="stable")[:10]
    ug = np.unique(gp)
    return {
        "por_condicion": filas,
        "lugar_de_dm_por_abs_dif_auroc": int(np.where(orden == 2)[0][0]) + 1,
        "orden_por_abs_dif_auroc": [COMUNES[k] for k in orden],
        "abs_dif_auroc_dm": round(float(absdif[2]), 4),
        "abs_dif_auroc_otras_22": {"max": round(float(otros.max()), 4), "mediana": round(float(np.median(otros)), 4)},
        "dm_dentro_del_rango_de_las_otras_22": bool(absdif[2] <= otros.max()),
        "movimiento_margen_placebo_vs_base": {"s5": round(mov(A5), 4), "t1": round(mov(A1), 4)},
        "brecha_caida_t1_menos_s5": round(float(d_o.mean()), 4),
        "origenes_top10": [{"origen": str(ug[k]), "aporte": round(float(d_o[k] / len(d_o)), 5)} for k in top],
        "fraccion_de_la_brecha_top10": round(float(d_o[top].sum() / d_o.sum()), 4),
        "origenes_con_aporte_distinto_de_cero": int((np.abs(d_o) > 1e-12).sum()),
        "n_origenes": int(len(d_o)),
    }


def paso3():
    from importlib import metadata
    out = {"paquetes": {}}
    corte0 = time.mktime(time.strptime("2026-11-11 23:45", "%Y-%m-%d %H:%M"))
    corte1 = time.mktime(time.strptime("2026-11-23 08:30", "%Y-%m-%d %H:%M"))
    for p in ("torch", "transformers", "accelerate", "numpy", "tokenizers", "safetensors"):
        try:
            d = metadata.distribution(p)
        except metadata.PackageNotFoundError:
            out["paquetes"][p] = None
            continue
        ruta = str(d._path)
        fechas = [os.path.getmtime(x) for x in [ruta] + glob.glob(os.path.join(ruta, "*"))]
        t = max(fechas)
        out["paquetes"][p] = {"version": d.version, "dist_info": os.path.relpath(ruta, RAIZ),
                              "modificado": time.strftime("%Y-%m-%d %H:%M", time.localtime(t)),
                              "cambio_entre_s5_y_t1": bool(corte0 < t < corte1)}
    sw = lambda *c: subprocess.run(c, capture_output=True, text=True).stdout.strip()
    out["macos"] = {"version": sw("sw_vers", "-productVersion"), "build": sw("sw_vers", "-buildVersion")}
    out["softwareupdate_history"] = sw("softwareupdate", "--history").splitlines()[-15:]
    hallazgos = []
    logs = [os.path.join(PROBES, "intervencion", "noche_s5.log"), os.path.join(T1DIR, "..", "cola.log"),
            os.path.join(T1DIR, "analisis.log")]
    for ruta in logs:
        if os.path.exists(ruta):
            for k, linea in enumerate(open(ruta, encoding="utf-8", errors="replace")):
                if any(w in linea.lower() for w in ("torch", "transformers", "version", "versión")):
                    hallazgos.append(f"{os.path.relpath(ruta, PROBES)}:{k + 1}: {linea.strip()[:200]}")
    out["versiones_en_registros"] = hallazgos[:40]
    return out


def paso_cpu(a):
    exigir()
    carpeta, sel, y, pares, gp = pares_y_origenes()
    P5 = np.load(os.path.join(S5DIR, "pyes.npy"))
    P1 = np.load(os.path.join(T1DIR, "pyes.npy"), mmap_mode="r")[:23].copy()
    assert json.load(open(os.path.join(S5DIR, "condiciones.json")))[2] == "desp2_sonda"
    assert json.load(open(os.path.join(T1DIR, "condiciones.json")))[2] == "desp2_dm"
    assert np.load(os.path.join(S5DIR, "hecho.npy")).all() and np.load(os.path.join(T1DIR, "hecho.npy")).all()
    res = {"regla_sha256": sha(REGLA), "paso1": paso1(P5, pares, gp)}
    print("Paso 1:", json.dumps(res["paso1"], ensure_ascii=False), flush=True)
    res["paso2"] = paso2(P5, P1, pares, gp)
    print("Paso 2:", json.dumps({k: v for k, v in res["paso2"].items() if k != "por_condicion"}, ensure_ascii=False),
          flush=True)
    for n, f in res["paso2"]["por_condicion"].items():
        print(f"  {n:<9} S5 {f['auroc_s5']:.4f} T1 {f['auroc_t1']:.4f} dif {f['dif_auroc_t1_menos_s5']:+.4f}  "
              f"P(Yes) mediana {f['pyes_dif_abs_mediana']:.4f} max {f['pyes_dif_abs_max']:.4f} rho {f['pyes_spearman']:.4f}")
    res["paso3"] = paso3()
    print("Paso 3:", json.dumps(res["paso3"], ensure_ascii=False, indent=1), flush=True)
    json.dump(res, open(os.path.join(AQUI, "cpu.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)


# ---------------------------------------------------------------- paso 4 (GPU)

N_A, N_B = 4, 32                     # (a) como S5, (b) como T1; (c) base y dirección de a una
N_COND = N_A + N_B + 2


class Diagnostico:
    def __init__(self):
        import control_fuerte as CF
        self.CF = CF
        self.c = CF.Corredor(NOMBRE)                                  # modelo, ganchos, direcciones de T1
        torch = self.c.torch
        z = np.load(os.path.join(S5DIR, "direcciones.npz"))
        self.U = torch.tensor(z["U"], device=self.c.disp)            # como intercambio.paso_correr
        self.Ht = torch.tensor(z["H"], device=self.c.disp)

    def grupo_a(self, i, ids2, m2, limpia, k):
        """Lote de 4 como S5: base, placebo, desp2_sonda, desp2_solo_lean; objetivo en torch sobre el dispositivo."""
        torch, c = self.c.torch, self.c
        L1, Dm = self.U.shape[2], self.U.shape[3]
        lim = torch.from_numpy(limpia).to(c.disp)
        signo = 1.0 if c.y[i] == 0 else -1.0
        with torch.no_grad():
            m = torch.einsum("cd,jcd->jc", lim, self.U[:, k])
        D = torch.zeros((N_A, L1, Dm), device=c.disp)
        T = torch.zeros((N_A, L1), device=c.disp)
        for j, (d, f) in enumerate(((None, 0), (0, 0.0), (0, 2.0), (1, 2.0))):
            if d is None:
                continue
            D[j] = self.U[d, k]
            T[j] = m[d] + f * signo * self.Ht[k]
        c.gan.poner(D, T, m2)
        try:
            with torch.no_grad():
                lg = c.modelo(input_ids=ids2.expand(N_A, -1), use_cache=False, logits_to_keep=1).logits[:, -1].float()
        finally:
            c.gan.quitar()
        pr = torch.softmax(lg, -1)
        sy, sn = c.si_no[" Yes"], c.si_no[" No"]
        return torch.stack([pr[:, sy], pr[:, sn], lg[:, sy], lg[:, sn]], 1).cpu().numpy()

    def fila(self, i):
        c = self.c
        ids2, m2, limpia, k = c.preparar(i)
        out = np.zeros((N_COND, 4), dtype=np.float32)
        out[:N_A] = self.grupo_a(i, ids2, m2, limpia, k)
        out[N_A:N_A + N_B] = c.lotes(i, list(range(N_B)), N_B, ids2, m2, limpia, k)
        out[N_A + N_B] = c.lotes(i, [0], 1, ids2, m2, limpia, k)[0]
        out[N_A + N_B + 1] = c.lotes(i, [2], 1, ids2, m2, limpia, k)[0]
        return out, (ids2, m2, limpia, k)


def paso_humo(a):
    exigir()
    import intercambio as S
    dg = Diagnostico()
    c, torch = dg.c, dg.c.torch
    filas = np.sort(c.pares[:4].ravel())
    P1 = np.load(os.path.join(T1DIR, "pyes.npy"), mmap_mode="r")
    dif = []
    for n, i in enumerate(filas):
        out, (ids2, m2, limpia, k) = dg.fila(i)
        if n == 0:
            q = list(range(8))
            DT = [c.direccion_objetivo(j, i, k, limpia) for j in q]
            L1, Dm = c.U_dm.shape[1:]
            D = torch.tensor(np.stack([d if d is not None else np.zeros((L1, Dm), np.float32) for d, _ in DT])).to(c.disp)
            T = torch.tensor(np.stack([t if t is not None else np.zeros(L1, np.float32) for _, t in DT])).to(c.disp)
            S.comprobar_ganchos(c.modelo, c.gan, ids2, m2, D, T, torch)
        dif.append(np.abs(norm(out[N_A:N_A + N_B]) - norm(np.asarray(P1[:N_B, i]))))
    dif = np.concatenate(dif)
    res = {"filas": [int(x) for x in filas], "b_vs_t1_pyes_dif_abs_mediana": round(float(np.median(dif)), 5),
           "b_vs_t1_pyes_dif_abs_max": round(float(dif.max()), 5)}
    res["pasa"] = res["b_vs_t1_pyes_dif_abs_mediana"] <= TOL
    json.dump(res, open(os.path.join(AQUI, "humo.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(json.dumps(res, ensure_ascii=False, indent=1), flush=True)
    if not res["pasa"]:
        sys.exit("Humo no pasa: (b) no reproduce las filas guardadas de T1.")


def paso_gpu(a):
    exigir()
    if not json.load(open(os.path.join(AQUI, "humo.json"), encoding="utf-8"))["pasa"]:
        sys.exit("El humo no pasó.")
    if subprocess.run(["pgrep", "-f", "control_fuerte.py --paso correr"], capture_output=True).returncode == 0:
        sys.exit("Hay una corrida de T1 en la GPU. Espera a que termine.")
    dg = Diagnostico()
    c = dg.c
    n = len(c.tren)
    ruta, ruta_h = os.path.join(AQUI, "pyes_gpu.npy"), os.path.join(AQUI, "hecho_gpu.npy")
    P = np.lib.format.open_memmap(ruta, mode="r+" if os.path.exists(ruta) else "w+", dtype=np.float32,
                                  shape=(N_COND, n, 4))
    hecho = np.load(ruta_h) if os.path.exists(ruta_h) else np.zeros(n, dtype=bool)
    t0, hechas = time.time(), 0
    for i in range(n):
        if hecho[i]:
            continue
        P[:, i] = dg.fila(i)[0]
        hecho[i] = True
        hechas += 1
        P.flush()
        np.save(ruta_h, hecho)
        if c.disp == "mps":
            c.torch.mps.empty_cache()
        if hechas % 25 == 0:
            spf = (time.time() - t0) / hechas
            falta = int((~hecho).sum())
            print(f"  {time.strftime('%Y-%m-%d %H:%M')} {hechas} filas, {spf:.1f} s/fila, faltan {falta} "
                  f"(unas {falta * spf / 3600:.1f} h)", flush=True)
    c.gan.cerrar()


def paso_analizar_gpu(a):
    exigir()
    carpeta, sel, y, pares, gp = pares_y_origenes()
    if not np.load(os.path.join(AQUI, "hecho_gpu.npy")).all():
        sys.exit("Faltan filas del paso 4.")
    G = np.load(os.path.join(AQUI, "pyes_gpu.npy"))
    P5 = np.load(os.path.join(S5DIR, "pyes.npy"))
    P1 = np.load(os.path.join(T1DIR, "pyes.npy"), mmap_mode="r")[:N_B].copy()
    t1 = json.load(open(os.path.join(T1DIR, "t1.json"), encoding="utf-8"))
    p99a, p99b = t1["azar_1000"]["p99"], t1["barajadas_200"]["p99"]
    W = W_de(norm(G), pares, gp)
    auc = W.mean(1)
    idx = remuestreo(W.shape[1])
    rW = np.array([W[:, ix].mean(1) for ix in idx])
    grupos = {"a_lote4_como_s5": (0, 2, P5[:N_A], slice(0, N_A)),
              "b_lote32_como_t1": (N_A, N_A + 2, P1, slice(N_A, N_A + N_B)),
              "c_de_a_una": (N_A + N_B, N_A + N_B + 1, None, None)}
    guardada_dm = {"a_lote4_como_s5": float(W_de(norm(P5[[2]]), pares, gp).mean()),
                   "b_lote32_como_t1": float(W_de(norm(P1[[2]]), pares, gp).mean())}
    res = {"regla_sha256": sha(REGLA), "p99_azar_t1": p99a, "p99_barajadas_t1": p99b}
    for nombre, (ib, idm, guard, sl) in grupos.items():
        caida = float(auc[ib] - auc[idm])
        r = {"base": round(float(auc[ib]), 4), "dm": round(float(auc[idm]), 4),
             "caida": [round(caida, 4), *ic(rW[:, ib] - rW[:, idm])],
             "criterio_nuevo_con_esta_caida": bool(caida > p99a and caida > p99b)}
        if guard is not None:
            d = np.abs(norm(G[sl]) - norm(guard))
            r["dm_auroc_guardada"] = round(guardada_dm[nombre], 4)
            r["dif_auroc_dm_con_guardada"] = round(float(auc[idm]) - guardada_dm[nombre], 4)
            r["pyes_dif_abs_mediana_con_guardada"] = round(float(np.median(d)), 5)
            r["pyes_dif_abs_max_con_guardada"] = round(float(d.max()), 5)
            r["reproduce"] = bool(abs(r["dif_auroc_dm_con_guardada"]) <= TOL and r["pyes_dif_abs_mediana_con_guardada"] <= TOL)
        res[nombre] = r
    json.dump(res, open(os.path.join(AQUI, "gpu.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(json.dumps(res, ensure_ascii=False, indent=1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--paso", required=True, choices=["cpu", "humo", "gpu", "analizar_gpu"])
    a = ap.parse_args()
    {"cpu": paso_cpu, "humo": paso_humo, "gpu": paso_gpu, "analizar_gpu": paso_analizar_gpu}[a.paso](a)


if __name__ == "__main__":
    main()
