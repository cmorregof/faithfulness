"""T5. Recálculo con capa fija de todo lo del Nivel B que usa la segunda lectura (media sobre Lean).

Regla: encargo_2026-11-23/regla_T5_recalculo_capa_fija.md (SHA-256 cc3900bf…, aprobada por Carlos el
24 nov 2026, marca APROBADO_regla_T5). No modifica nada: importa analizar_pares, probe_referencia y
analisis_s2_s3. La única diferencia con la referencia es que a correr_condicion se le pasa solo la capa
fija ⌊2(L1 − 1)/3⌋ (índice 0 = embeddings), así que la selección anidada queda trivial.

Uso (desde la raíz de Proyecto Godel):
  nice -n 10 biblioteca/.venv/bin/python -I probes/encargo_2026-11-23/t5/recalculo_capa_fija.py [--modelos qwen3_4b ...]
"""
import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_v, "1")

import argparse
import hashlib
import json
import sys
import time

import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
ENCARGO = os.path.dirname(AQUI)
PROBES = os.path.dirname(ENCARGO)
for _p in ("nivel_b", "referencia", "sin_pregunta"):
    sys.path.insert(0, os.path.join(PROBES, _p))
import analizar_pares as AP  # noqa: E402
import probe_referencia as R  # noqa: E402
import analisis_s2_s3 as S  # noqa: E402

REGLA = os.path.join(ENCARGO, "regla_T5_recalculo_capa_fija.md")
MARCA = os.path.join(ENCARGO, "APROBADO_regla_T5")
MODELOS = ("qwen3_4b", "olmo2_7b", "llama31_8b", "gemma3_4b")
JOBS = 2
T2 = os.path.join(PROBES, "nivel_b", "segunda_implementacion_2026-11-23", "resultados.json")
CONTROLES = ("ngramas", "cruzada", "p_yes", "combinada")


def capa_fija(L1):
    return (2 * (L1 - 1)) // 3


def exigir_marca():
    sha = hashlib.sha256(open(REGLA, "rb").read()).hexdigest()
    if not os.path.exists(MARCA) or sha not in open(MARCA, encoding="utf-8").read():
        sys.exit("Falta APROBADO_regla_T5 con el SHA-256 de la regla tal como está. No corro.")


def una_capa(carpeta, variante, sel):
    X = R.acts(carpeta, variante, "media_lean", sel)
    L1 = X.shape[1]
    k = capa_fija(L1)
    Xk = np.ascontiguousarray(X[:, [k]])
    del X
    return Xk, L1, k


def modelo(nombre):
    t0 = time.time()
    carpeta = os.path.join(PROBES, "activaciones", "nivel_b_" + nombre)
    d = S.datos_b(carpeta)
    y, g, pares, gp, info = d["y"], d["g"], d["pares"], d["gp"], d["info_par"]
    print(f"{nombre}: {len(pares)} pares en {len(np.unique(gp))} orígenes", flush=True)

    P = {}
    for v, clave in (("completo", "full_media_fija"), ("solo_lean", "lean_media_fija")):
        X, L1, k = una_capa(carpeta, v, d["sel"])
        res = R.correr_condicion(X, y, g, R.SEMILLAS, JOBS)
        P[clave] = R.puntajes(res, len(y))[0]
        print(f"  {clave} (capa {k} de {L1 - 1}): AUROC_p {AP.auc_p(P[clave], pares, gp):.4f} "
              f"({time.time() - t0:.0f} s)", flush=True)
    P["ngramas"] = R.superficie(d["lean"], d["nl"], y, g, R.SEMILLAS, True, JOBS)[0]
    F = np.array([AP.rasgos_cruzados(n, le) for n, le in zip(d["nl"], d["lean"])], dtype=float)
    P["cruzada"] = AP.cruzada(F, y, g, R.SEMILLAS)
    P["combinada"] = S.combinada(d["lean"], d["nl"], F, y, g, R.SEMILLAS)
    py = np.load(os.path.join(carpeta, "pyes_completo.npy"))[d["sel"]]
    P["p_yes"] = py[:, 4] / np.maximum(py[:, 4] + py[:, 5], 1e-12)
    print(f"  controles listos ({time.time() - t0:.0f} s)", flush=True)

    def bloque(m):
        p, o = pares[m], gp[m]
        if len(p) < 10:
            return {"n_pares": int(len(p)), "nota": "menos de 10 pares; no se reporta"}
        panel = AP.boot_p([P["full_media_fija"], P["lean_media_fija"]], p, o)
        return {"n_pares": int(len(p)), "n_origenes": int(len(np.unique(o))),
                "panel": dict(zip(("full", "lean_only", "delta"), map(list, panel))),
                "auroc": {c: list(AP.boot_p([P[c]], p, o)[0]) for c in CONTROLES},
                "full_media_fija_menos": {c: list(AP.boot_p([P["full_media_fija"], P[c]], p, o)[2])
                                          for c in CONTROLES}}

    c2 = np.array([i["regla"].startswith("C2") for i in info])
    c3 = np.array([i["regla"].startswith("C3") for i in info])
    out = {"modelo": nombre, "L1": int(L1), "capa_fija": int(k), "n_pares": int(len(pares)),
           "n_origenes": int(len(np.unique(gp))), "semillas": list(R.SEMILLAS),
           "principal": bloque(np.ones(len(pares), bool)), "sin_C2": bloque(~c2),
           "familia_A": bloque(np.array([i["familia"] == "A" for i in info])),
           "familia_B": bloque(np.array([i["familia"] == "B" for i in info])),
           "C2": bloque(c2), "C3": bloque(c3)}
    dif = out["principal"]["full_media_fija_menos"]
    out["supera_en_la_segunda_lectura"] = {c: bool(dif[c][1] > 0) for c in ("ngramas", "cruzada", "p_yes")}
    out["supera_los_tres"] = all(out["supera_en_la_segunda_lectura"].values())
    out["segundos"] = round(time.time() - t0, 1)
    np.savez(os.path.join(AQUI, f"puntajes_{nombre}.npz"), fila_activaciones=d["sel"], y=y, archivo=g,
             pares=pares, origen_par=gp, capa_fija=k, **P)
    return out


def comprobar(out):
    """§4 de la regla: panel frente a T2 (capa fija) dentro de 0,005; controles frente a S3."""
    t2 = json.load(open(T2, encoding="utf-8"))["modelos"]
    filas, ok = [], True
    for m, r in out.items():
        ii = t2[m]["lectura_ii"]
        pan = r["principal"]["panel"]
        if t2[m]["capa_fija_ii"] != r["capa_fija"]:
            ok = False
            filas.append((m, "capa", t2[m]["capa_fija_ii"], r["capa_fija"], None))
        for a, b in (("full", "auroc_full"), ("lean_only", "auroc_lean_only"), ("delta", "delta")):
            dif = pan[a][0] - ii[b]
            ok &= abs(dif) <= 0.005
            filas.append((m, a, ii[b], pan[a][0], dif))
        s3 = json.load(open(os.path.join(PROBES, "sin_pregunta", "resultados", f"s3_{m}.json"), encoding="utf-8"))
        for c in CONTROLES:
            dif = r["principal"]["auroc"][c][0] - s3["principal"]["auroc"][c][0]
            ok &= abs(dif) < 1e-9
            filas.append((m, "control_" + c, s3["principal"]["auroc"][c][0], r["principal"]["auroc"][c][0], dif))
    return ok, filas


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--modelos", nargs="+", default=list(MODELOS))
    a = ap.parse_args()
    exigir_marca()
    out = {}
    for m in a.modelos:
        out[m] = modelo(m)
        json.dump(out, open(os.path.join(AQUI, "resultados.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    ok, filas = comprobar(out)
    print("\nComprobaciones (§4): modelo, cifra, referencia, T5, diferencia")
    for f in filas:
        print("  ", *[f"{x:.4f}" if isinstance(x, float) else x for x in f])
    print("TODAS PASAN" if ok else "ALGUNA NO PASA: parar y reportar")
    json.dump({"pasan": bool(ok), "filas": filas, "resultados": out},
              open(os.path.join(AQUI, "resultados.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)


if __name__ == "__main__":
    main()
