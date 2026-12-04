"""T5 con el ajuste convergido (decisión de Carlos, 24 nov 2026: «Ajuste convergido»).
Sin ajustar sondas nuevas: toma los puntajes por fila de full y lean_only con capa fija y ajuste convergido
(t5b/puntajes_<modelo>_convergido.npz) y los de los controles (t5/puntajes_<modelo>.npz, que reproducen S3), y
calcula con analizar_pares.boot_p los mismos bloques que t5/recalculo_capa_fija.py."""
import json, os, sys
import numpy as np
AQUI = os.path.dirname(os.path.abspath(__file__)); T5 = os.path.dirname(AQUI); ENC = os.path.dirname(T5); PROBES = os.path.dirname(ENC)
for p in ("nivel_b", "referencia", "sin_pregunta"):
    sys.path.insert(0, os.path.join(PROBES, p))
import analizar_pares as AP
import analisis_s2_s3 as S
CONTROLES = ("ngramas", "cruzada", "p_yes", "combinada")
out = {}
for m in ("qwen3_4b", "olmo2_7b", "llama31_8b", "gemma3_4b"):
    a = np.load(os.path.join(T5, f"puntajes_{m}.npz")); b = np.load(os.path.join(ENC, "t5b", f"puntajes_{m}_convergido.npz"))
    assert (a["fila_activaciones"] == b["fila_activaciones"]).all()
    d = S.datos_b(os.path.join(PROBES, "activaciones", "nivel_b_" + m))
    assert (d["sel"] == a["fila_activaciones"]).all() and (d["pares"] == a["pares"]).all()
    P = {"full": b["full"], "lean_only": b["lean_only"], **{c: a[c] for c in CONTROLES}}
    pares, gp, info = d["pares"], d["gp"], d["info_par"]
    def bloque(mask):
        p, o = pares[mask], gp[mask]
        pan = AP.boot_p([P["full"], P["lean_only"]], p, o)
        return {"n_pares": int(len(p)), "panel": dict(zip(("full", "lean_only", "delta"), map(list, pan))),
                "full_menos": {c: list(AP.boot_p([P["full"], P[c]], p, o)[2]) for c in CONTROLES}}
    c2 = np.array([i["regla"].startswith("C2") for i in info]); c3 = np.array([i["regla"].startswith("C3") for i in info])
    out[m] = {"capa_fija": int(a["capa_fija"]), "principal": bloque(np.ones(len(pares), bool)), "sin_C2": bloque(~c2),
              "familia_A": bloque(np.array([i["familia"] == "A" for i in info])),
              "familia_B": bloque(np.array([i["familia"] == "B" for i in info])), "C2": bloque(c2), "C3": bloque(c3)}
    dif = out[m]["principal"]["full_menos"]
    out[m]["supera_los_tres"] = all(dif[c][1] > 0 for c in ("ngramas", "cruzada", "p_yes"))
    out[m]["sin_C2_todos_los_margenes_positivos"] = all(v[1] > 0 for v in out[m]["sin_C2"]["full_menos"].values())
json.dump(out, open(os.path.join(AQUI, "resultados.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
f = lambda t: f"{t[0]:+.3f} [{t[1]:+.3f}, {t[2]:+.3f}]"
for m, r in out.items():
    p = r["principal"]
    print(m, "full %.3f lean %.3f d %s" % (p["panel"]["full"][0], p["panel"]["lean_only"][0], f(p["panel"]["delta"])))
    print("   menos", {c: f(v) for c, v in p["full_menos"].items()}, "supera3", r["supera_los_tres"])
    print("   sinC2", {c: f(v) for c, v in r["sin_C2"]["full_menos"].items()}, "todos>0", r["sin_C2_todos_los_margenes_positivos"])
