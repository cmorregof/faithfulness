"""T1. Control fuerte de la intervención del Nivel B (regla_T1_control_fuerte.md, 23 nov 2026).

Reutiliza sin cambios probes/intervencion/intercambio.py (ganchos `Desplazar`, `rutas`, prompt, lectura de
P(Yes)) y las direcciones publicadas (resultados_s5/<modelo>/direcciones.npz: diferencia de medias U[0], H,
particiones). Añade 1000 direcciones al azar (semillas 2000 a 2999, la construcción de intercambio.py) y 200
direcciones de etiquetas barajadas dentro de cada par (semillas 900000 a 900199).

Condiciones por fila (1203): base, placebo (f = 0, diferencia de medias), desp2_dm, desp2_azar_000..999,
desp2_barajada_000..199. Todas con f = 2 y el h verdadero.

Pasos (desde la raíz de Proyecto Godel; PY=biblioteca/.venv/bin/python):
  $PY -I probes/encargo_2026-11-23/control_fuerte.py --paso direcciones --nombre qwen3_4b
  HF_HUB_OFFLINE=1 $PY -I probes/encargo_2026-11-23/control_fuerte.py --paso humo --nombre qwen3_4b
  HF_HUB_OFFLINE=1 $PY -I probes/encargo_2026-11-23/control_fuerte.py --paso correr --nombre qwen3_4b --lote N
  $PY -I probes/encargo_2026-11-23/control_fuerte.py --paso analizar --nombre qwen3_4b
"""
import argparse
import hashlib
import json
import os
import sys
import time

import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
PROBES = os.path.dirname(AQUI)
for _p in (os.path.join(PROBES, "intervencion"), PROBES, os.path.join(PROBES, "nivel_b"),
           os.path.join(PROBES, "referencia")):
    sys.path.insert(0, _p)
import intercambio as S  # noqa: E402

REGLA = os.path.join(AQUI, "regla_T1_control_fuerte.md")
MARCA = os.path.join(AQUI, "APROBADO_regla_T1")
SHA_GUION_S5 = "8c948cd81e344b83bc198b7bb80a16b16ca31b0ebee5a25fd431028c36595e23"
N_AZAR, N_BAR = 1000, 200
# Enmienda aprobada el 24 nov 2026 (enmienda_T1_llama_gemma.md, 2f8df6ab…): en Llama-3.1 y Gemma-3, las 200
# primeras al azar y las 100 primeras barajadas de las ya construidas (303 condiciones). main() lo aplica.
ENMIENDA = {"llama31_8b": (200, 100), "gemma3_4b": (200, 100)}
ENMIENDA_DOC = os.path.join(AQUI, "enmienda_T1_llama_gemma.md")
MARCA_ENMIENDA = os.path.join(AQUI, "APROBADO_enmienda_T1")
SEM_AZAR, SEM_BAR = 2000, 900000
F = 2.0
N_BOOT = 2000
UMBRAL_VIVA, UMBRAL_BASE = 0.05, 0.2          # los de replica_s5.py


def sha(ruta):
    return hashlib.sha256(open(ruta, "rb").read()).hexdigest()


def exigir():
    if not os.path.exists(MARCA) or sha(REGLA) not in open(MARCA, encoding="utf-8").read():
        sys.exit("regla_T1 no aprobada o cambiada después de aprobarse. No corro.")
    if sha(os.path.join(PROBES, "intervencion", "intercambio.py")) != SHA_GUION_S5:
        sys.exit("intercambio.py no es el de S5. No corro.")
    if N_AZAR != 1000 and (not os.path.exists(MARCA_ENMIENDA)
                           or sha(ENMIENDA_DOC) not in open(MARCA_ENMIENDA, encoding="utf-8").read()):
        sys.exit("Enmienda de T1 no aprobada o cambiada después de aprobarse. No corro.")


def salida(nombre):
    d = os.path.join(AQUI, "control_fuerte", nombre)
    os.makedirs(d, exist_ok=True)
    return d


def nombres_condiciones():
    return (["base", "placebo", "desp2_dm"] + [f"desp2_azar_{j:03d}" for j in range(N_AZAR)]
            + [f"desp2_barajada_{b:03d}" for b in range(N_BAR)])


# ---------------------------------------------------------------- direcciones (CPU)

def paso_direcciones(a):
    import ablacion as A
    import probe_referencia as R
    carpeta, indice, s5 = S.rutas(a.nombre)
    z = np.load(os.path.join(s5, "direcciones.npz"))
    tren, sel, y, g, pares, gp = A.cargar_pares(carpeta, indice)
    assert (z["sel"] == sel).all() and (z["y"] == y).all()
    U0 = z["U"]                                                      # (22, K, L1, D)
    _, K, L1, D = U0.shape
    pliegues = R.particiones(y, g, 0)
    pliegue_de = np.full(len(y), -1)
    for k, (_, te) in enumerate(pliegues):
        pliegue_de[te] = k
    assert (pliegue_de == z["pliegue_de"]).all(), "las particiones no son las de S5"
    out = salida(a.nombre)

    # 1a: 1000 direcciones al azar, la misma construcción de intercambio.paso_direcciones
    azar = np.lib.format.open_memmap(os.path.join(out, "azar.npy"), mode="w+", dtype=np.float32, shape=(N_AZAR, L1, D))
    for j in range(N_AZAR):
        v = np.random.default_rng(SEM_AZAR + j).standard_normal((L1, D))
        azar[j] = v / np.linalg.norm(v, axis=1, keepdims=True)
    azar.flush()
    igual20 = float(np.abs(azar[:20] - U0[2:22, 0]).max())
    assert igual20 == 0.0, f"las 20 primeras no reproducen las del artículo (máx {igual20})"

    # 1b: etiquetas barajadas dentro de cada par
    Xc = R.acts(carpeta, "completo", "media_lean", sel)
    intercambia = np.zeros((N_BAR, len(pares)), dtype=bool)
    ybar = np.zeros((N_BAR, len(y)), dtype=np.int8)
    bar = np.lib.format.open_memmap(os.path.join(out, "barajadas.npy"), mode="w+", dtype=np.float32,
                                    shape=(N_BAR, K, L1, D))
    cos_dm = np.zeros((N_BAR, K, L1), dtype=np.float32)
    misma_particion = None
    for b in range(N_BAR):
        sw = np.random.default_rng(SEM_BAR + b).random(len(pares)) < 0.5
        intercambia[b] = sw
        yb = y.copy()
        yb[pares[sw, 0]], yb[pares[sw, 1]] = y[pares[sw, 1]], y[pares[sw, 0]]
        ybar[b] = yb
        if b == 0:
            misma_particion = all((np.sort(t1) == np.sort(t2)).all()
                                  for (_, t1), (_, t2) in zip(R.particiones(yb, g, 0), pliegues))
        for k, (tr, _) in enumerate(pliegues):
            d = Xc[tr][yb[tr] == 1].mean(0) - Xc[tr][yb[tr] == 0].mean(0)
            u = d / np.maximum(np.linalg.norm(d, axis=1, keepdims=True), 1e-12)
            bar[b, k] = u
            cos_dm[b, k] = np.einsum("cd,cd->c", u, U0[0, k])
    bar.flush()
    np.savez(os.path.join(out, "direcciones_cf.npz"), semillas_azar=np.arange(SEM_AZAR, SEM_AZAR + N_AZAR),
             semillas_barajada=np.arange(SEM_BAR, SEM_BAR + N_BAR), intercambia=intercambia, y_barajada=ybar,
             pares=pares, y=y, pliegue_de=pliegue_de, cos_barajada_dm=cos_dm)
    info = {"modelo": a.nombre, "L1": int(L1), "D": int(D), "n_filas": int(len(y)), "n_pares": int(len(pares)),
            "n_origenes": int(len(np.unique(gp))), "condiciones": len(nombres_condiciones()),
            "azar_20_primeras_identicas_a_s5": True,
            "particiones_con_etiquetas_barajadas_b0_identicas": bool(misma_particion),
            "fraccion_pares_intercambiados_media": round(float(intercambia.mean()), 4),
            "coseno_abs_barajada_vs_dm": {"mediana": round(float(np.median(np.abs(cos_dm))), 4),
                                          "p99": round(float(np.quantile(np.abs(cos_dm), 0.99)), 4)}}
    json.dump(info, open(os.path.join(out, "direcciones.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=2)
    print(json.dumps(info, ensure_ascii=False, indent=2), flush=True)


# ---------------------------------------------------------------- pasada por el modelo (MPS)

class Corredor:
    def __init__(self, nombre):
        import ablacion as A
        import pyarrow.parquet as pq
        import torch
        from transformers import AutoModelForCausalLM, AutoTokenizer
        import extraer
        self.A, self.torch, self.extraer = A, torch, extraer
        carpeta, indice, s5 = S.rutas(nombre)
        self.carpeta = carpeta
        z = np.load(os.path.join(s5, "direcciones.npz"))
        out = salida(nombre)
        cf = np.load(os.path.join(out, "direcciones_cf.npz"))
        self.tren, self.sel, self.y, g, self.pares, self.gp = A.cargar_pares(carpeta, indice)
        assert (z["sel"] == self.sel).all() and (cf["y"] == self.y).all()
        self.pliegue_de = z["pliegue_de"]
        self.U_dm = z["U"][0].astype(np.float32)                     # (K, L1, D)
        self.H = z["H"].astype(np.float32)                           # (K, L1)
        self.Cg, self.capa = z["Cg"][0], int(z["capa"])
        self.azar = np.load(os.path.join(out, "azar.npy"), mmap_mode="r")
        self.bar = np.load(os.path.join(out, "barajadas.npy"), mmap_mode="r")
        self.ybar = cf["y_barajada"]
        meta = json.load(open(os.path.join(carpeta, "meta.json"), encoding="utf-8"))
        self.disp = "mps" if torch.backends.mps.is_available() else "cpu"
        self.tok = AutoTokenizer.from_pretrained(meta["modelo"], revision=meta["revision"])
        self.modelo = AutoModelForCausalLM.from_pretrained(
            meta["modelo"], revision=meta["revision"],
            dtype=getattr(torch, meta.get("dtype_modelo") or "bfloat16")).to(self.disp).eval()
        self.si_no = extraer.ids_si_no(self.tok)
        self.pre = self.tok(extraer.PREFIJO_RESPUESTA, add_special_tokens=False, return_tensors="pt")["input_ids"]
        self.chat = bool(meta.get("plantilla_chat", True))
        self.filas_pq = pq.read_table(os.path.join(os.path.dirname(indice), "pares_nivel_b.parquet")).to_pylist()
        self.gan = S.Desplazar(self.modelo)
        self._k_bar = None

    def bar_de(self, k):
        if self._k_bar != k:
            self._bar_k = np.ascontiguousarray(self.bar[:, k])        # (N_BAR, L1, D)
            self._k_bar = k
        return self._bar_k

    def preparar(self, i):
        torch = self.torch
        fila = self.filas_pq[self.tren[i]["id"]]
        prompt, (c0, c1) = self.extraer.construir_prompt(self.tok, fila, "completo", self.chat)
        ids, mascara = self.A.mascara_lean(self.tok, prompt, c0, c1, torch)
        ids2 = torch.cat([ids, self.pre], 1).to(self.disp)
        mascara2 = torch.cat([mascara, torch.zeros(self.pre.shape[1], dtype=torch.bool)]).to(self.disp)
        with torch.no_grad():
            hs = self.modelo(input_ids=ids2, use_cache=False, output_hidden_states=True).hidden_states
            mf = mascara2.float()
            limpia = torch.stack([(h[0].float() * mf[:, None]).sum(0) / mf.sum() for h in hs]).cpu().numpy()
        del hs
        k = int(self.pliegue_de[i])
        return ids2, mascara2, limpia.astype(np.float32), k

    def direccion_objetivo(self, j, i, k, limpia):
        """(D (L1, Dm) o None, T (L1,)) de la condición j para la fila i."""
        s = 1.0 if self.y[i] == 0 else -1.0                         # inadecuada: hacia la media de las adecuadas
        if j == 0:
            return None, None
        if j in (1, 2):
            u = self.U_dm[k]
            f = 0.0 if j == 1 else F
        elif j < 3 + N_AZAR:
            u, f = self.azar[j - 3], F
        else:
            b = j - 3 - N_AZAR
            u, f = self.bar_de(k)[b], F
            s = 1.0 if self.ybar[b, i] == 0 else -1.0
        m = np.einsum("cd,cd->c", limpia, u)
        return u, m + f * s * self.H[k]

    def lotes(self, i, conds, lote, ids2, mascara2, limpia, k):
        """P(Yes), P(No), logit Yes, logit No para las condiciones `conds` de la fila i."""
        torch = self.torch
        L1, Dm = self.U_dm.shape[1:]
        out = np.zeros((len(conds), 4), dtype=np.float32)
        for ini in range(0, len(conds), lote):
            q = conds[ini:ini + lote]
            D = np.zeros((len(q), L1, Dm), dtype=np.float32)
            T = np.zeros((len(q), L1), dtype=np.float32)
            for r, j in enumerate(q):
                u, t = self.direccion_objetivo(j, i, k, limpia)
                if u is not None:
                    D[r], T[r] = u, t
            self.gan.poner(torch.from_numpy(D).to(self.disp), torch.from_numpy(T).to(self.disp), mascara2)
            try:
                with torch.no_grad():
                    lg = self.modelo(input_ids=ids2.expand(len(q), -1), use_cache=False,
                                     logits_to_keep=1).logits[:, -1].float()
            finally:
                self.gan.quitar()
            pr = torch.softmax(lg, -1)
            sy, sn = self.si_no[" Yes"], self.si_no[" No"]
            out[ini:ini + len(q)] = torch.stack([pr[:, sy], pr[:, sn], lg[:, sy], lg[:, sn]], 1).cpu().numpy()
        return out


def paso_humo(a):
    """4 pares: ganchos, base frente al P(Yes) guardado, coordenada limpia frente a la guardada, y cronómetro
    de lotes. No calcula ninguna AUROC."""
    exigir()
    c = Corredor(a.nombre)
    torch = c.torch
    filas = np.sort(c.pares[:4].ravel())
    conds = [0, 1, 2] + list(range(3, 3 + 20)) + list(range(3 + N_AZAR, 3 + N_AZAR + 8))
    guardado = np.load(os.path.join(c.carpeta, "pyes_completo.npy"), mmap_mode="r")
    viva, dif_base = [], []
    for n, i in enumerate(filas):
        ids2, m2, limpia, k = c.preparar(i)
        viva.append(abs(float(limpia[c.capa] @ c.U_dm[k, c.capa]) - float(c.Cg[i, c.capa])) / float(c.H[k, c.capa]))
        if n == 0:
            q = conds[:8]
            DT = [c.direccion_objetivo(j, i, k, limpia) for j in q]
            L1, Dm = c.U_dm.shape[1:]
            D = torch.tensor(np.stack([d if d is not None else np.zeros((L1, Dm), np.float32) for d, _ in DT])).to(c.disp)
            T = torch.tensor(np.stack([t if t is not None else np.zeros(L1, np.float32) for _, t in DT])).to(c.disp)
            S.comprobar_ganchos(c.modelo, c.gan, ids2, m2, D, T, torch)
        P = c.lotes(i, conds, 4, ids2, m2, limpia, k)
        dif_base.append(abs(float(P[0, 0]) - float(guardado[c.sel[i], 4])))
    # cronómetro: una fila, 64 condiciones (base, placebo y al azar), con cada lote
    i = filas[0]
    ids2, m2, limpia, k = c.preparar(i)
    cron = {}
    qc = [0, 1] + list(range(3, 3 + 62))
    for lote in (4, 8, 16, 32):
        try:
            c.lotes(i, qc[:lote], lote, ids2, m2, limpia, k)                      # calentamiento
            torch.mps.synchronize() if c.disp == "mps" else None
            t0 = time.time()
            c.lotes(i, qc, lote, ids2, m2, limpia, k)
            torch.mps.synchronize() if c.disp == "mps" else None
            cron[lote] = round((time.time() - t0) / len(qc), 4)
        except RuntimeError as e:
            cron[lote] = f"falla: {str(e)[:120]}"
            break
    validos = {l: t for l, t in cron.items() if isinstance(t, float)}
    mejor = min(validos, key=validos.get)
    res = {"modelo": a.nombre, "filas": [int(x) for x in filas], "tokens_prompt": int(ids2.shape[1]),
           "coordenada_viva_vs_guardada_en_h": {"mediana": round(float(np.median(viva)), 4), "max": round(float(max(viva)), 4)},
           "base_vs_pyes_guardado_max_abs": round(float(max(dif_base)), 5),
           "segundos_por_condicion_segun_lote": cron, "lote_elegido": int(mejor),
           "horas_estimadas_754_filas": round(754 * len(nombres_condiciones()) * validos[mejor] / 3600, 1)}
    mal = []
    if not res["coordenada_viva_vs_guardada_en_h"]["mediana"] <= UMBRAL_VIVA:
        mal.append("coordenada limpia")
    if not res["base_vs_pyes_guardado_max_abs"] <= UMBRAL_BASE:
        mal.append("P(Yes) de base")
    res["pasa"] = not mal
    json.dump(res, open(os.path.join(salida(a.nombre), "humo.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=2)
    print(json.dumps(res, ensure_ascii=False, indent=2), flush=True)
    if mal:
        sys.exit("Humo no pasa: " + ", ".join(mal))


def paso_correr(a):
    exigir()
    humo = json.load(open(os.path.join(salida(a.nombre), "humo.json"), encoding="utf-8"))
    if not humo["pasa"]:
        sys.exit("El humo de este modelo no pasó.")
    lote = a.lote or humo["lote_elegido"]
    c = Corredor(a.nombre)
    out = salida(a.nombre)
    nombres = nombres_condiciones()
    n = len(c.tren)
    ruta = os.path.join(out, "pyes.npy")
    P = np.lib.format.open_memmap(ruta, mode="r+" if os.path.exists(ruta) else "w+", dtype=np.float32,
                                  shape=(len(nombres), n, 4))
    ruta_h = os.path.join(out, "hecho.npy")
    hecho = np.load(ruta_h) if os.path.exists(ruta_h) else np.zeros(n, dtype=bool)
    json.dump(nombres, open(os.path.join(out, "condiciones.json"), "w"))
    orden = np.argsort(c.pliegue_de, kind="stable")                  # por partición: carga cada bloque barajado una vez
    conds = list(range(len(nombres)))
    t0, hechas = time.time(), 0
    for i in orden:
        if hecho[i]:
            continue
        ids2, m2, limpia, k = c.preparar(i)
        P[:, i] = c.lotes(i, conds, lote, ids2, m2, limpia, k)
        hecho[i] = True
        hechas += 1
        # 23 nov, 13:2x: arreglo técnico, no toca ningún cálculo. Guardar cada fila y vaciar la caché de MPS,
        # porque el proceso crecía de 11 a 14 GB y el Mac entraba en swap.
        P.flush()
        np.save(ruta_h, hecho)
        if c.disp == "mps":
            c.torch.mps.empty_cache()
        if hechas % 5 == 0:
            spf = (time.time() - t0) / hechas
            falta = int((~hecho).sum())
            print(f"  {time.strftime('%Y-%m-%d %H:%M')} {hechas} filas en esta sesión, {spf:.0f} s/fila, faltan {falta} "
                  f"(unas {falta * spf / 3600:.1f} h)", flush=True)
    P.flush()
    np.save(ruta_h, hecho)
    c.gan.cerrar()
    json.dump({"lote": lote, "segundos_por_fila_esta_sesion": round((time.time() - t0) / max(hechas, 1), 1),
               "filas_hechas": int(hecho.sum()), "fin": time.strftime("%Y-%m-%d %H:%M:%S %z")},
              open(os.path.join(out, "corrida.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=2)


# ---------------------------------------------------------------- análisis (CPU)

def paso_analizar(a):
    exigir()
    import ablacion as A
    import analizar_pares as AP
    carpeta, indice, _ = S.rutas(a.nombre)
    tren, sel, y, g, pares, gp = A.cargar_pares(carpeta, indice)
    out = salida(a.nombre)
    P = np.load(os.path.join(out, "pyes.npy"))
    hecho = np.load(os.path.join(out, "hecho.npy"))
    if not hecho.all():
        sys.exit(f"Faltan {int((~hecho).sum())} filas.")
    nombres = nombres_condiciones()
    Sx = P[:, :, 0] / np.maximum(P[:, :, 0] + P[:, :, 1], 1e-12)
    W = np.array([AP.por_origen(AP.w_pares(s, pares), gp) for s in Sx])            # (condición, origen)
    auc = W.mean(1)
    m = W.shape[1]
    idx = np.random.default_rng(0).integers(0, m, (N_BOOT, m))
    rW = np.array([W[:, ix].mean(1) for ix in idx])                               # (réplica, condición)
    ic = lambda v: [round(float(x), 4) for x in np.percentile(v, [2.5, 97.5])]
    caida = auc[0] - auc
    az = np.arange(3, 3 + N_AZAR)
    br = np.arange(3 + N_AZAR, 3 + N_AZAR + N_BAR)
    dm = 2
    c_dm = float(caida[dm])

    def distribucion(ix):
        v = caida[ix]
        q99 = float(np.quantile(v, 0.99))
        return {"n": int(len(v)), "media": round(float(v.mean()), 4), "dt": round(float(v.std(ddof=1)), 4),
                "percentiles": {str(p): round(float(np.quantile(v, p / 100)), 4) for p in (1, 5, 50, 95, 99)},
                "max": round(float(v.max()), 4), "p99": round(q99, 6),
                "percentil_empirico_de_dm": round(float((v < c_dm).mean()), 4),
                "n_iguales_o_mayores_que_dm": int((v >= c_dm).sum()),
                "p_empirico": round(float((1 + (v >= c_dm).sum()) / (len(v) + 1)), 5),
                "dm_supera_p99": bool(c_dm > q99),
                "dm_menos_media": [round(c_dm - float(v.mean()), 4), *ic(rW[:, ix].mean(1) - rW[:, dm])]}

    d_az, d_br = distribucion(az), distribucion(br)
    az20 = az[:20]
    res = {
        "modelo": a.nombre, "n_pares": int(len(pares)), "n_origenes": int(m), "regla_sha256": sha(REGLA),
        "enmienda_sha256": sha(ENMIENDA_DOC) if N_AZAR != 1000 else None, "n_azar": N_AZAR, "n_barajadas": N_BAR,
        "base": {"auroc": round(float(auc[0]), 4), "ic": ic(rW[:, 0])},
        "placebo": {"auroc": round(float(auc[1]), 4)},
        "dm": {"auroc": round(float(auc[dm]), 4), "caida": [round(c_dm, 4), *ic(rW[:, 0] - rW[:, dm])]},
        f"azar_{N_AZAR}": d_az, f"barajadas_{N_BAR}": d_br,
        "azar_20_originales": {"n_iguales_o_mayores_que_dm": int((caida[az20] >= c_dm).sum()),
                               "media": round(float(caida[az20].mean()), 4), "max": round(float(caida[az20].max()), 4)},
        "criterio_nuevo_cumplido": bool(d_az["dm_supera_p99"] and d_br["dm_supera_p99"]),
        f"criterio_viejo_con_{N_AZAR}_cumplido": bool(d_az["dm_menos_media"][1] > 0),
        "caidas_azar": [round(float(x), 5) for x in caida[az]],
        "caidas_barajadas": [round(float(x), 5) for x in caida[br]],
    }
    json.dump(res, open(os.path.join(out, "t1.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=2)
    print(json.dumps({k: v for k, v in res.items() if not k.startswith("caidas_")}, ensure_ascii=False, indent=2))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--paso", required=True, choices=["direcciones", "humo", "correr", "analizar"])
    ap.add_argument("--nombre", required=True, choices=["qwen3_4b", "olmo2_7b", "llama31_8b", "gemma3_4b"])
    ap.add_argument("--lote", type=int, default=None)
    a = ap.parse_args()
    global N_AZAR, N_BAR
    if a.nombre in ENMIENDA:
        N_AZAR, N_BAR = ENMIENDA[a.nombre]
        if a.paso == "direcciones":
            sys.exit("Con la enmienda se usan las direcciones ya construidas (1000 y 200); no se reconstruyen.")
    {"direcciones": lambda a: (exigir(), paso_direcciones(a)), "humo": paso_humo,
     "correr": paso_correr, "analizar": paso_analizar}[a.paso](a)


if __name__ == "__main__":
    main()
