# Regla T2. Segunda implementación independiente del Nivel B

Fecha: 23 de noviembre de 2026. Se escribe antes de lanzar el agente.

**Qué se puede decir al final, y qué no.** `probe.py` es la implementación escrita a mano por Carlos y no calcula el Nivel B. Esta tarea no la completa. Produce lo mismo que se hizo en el Nivel C: una segunda implementación, escrita por un agente que no ve el código de referencia, que se compara con las cifras publicadas. El artículo podrá decir «una segunda implementación independiente, escrita por un agente sin acceso al código de referencia, reproduce la Tabla del Nivel B dentro de 0.005» si eso ocurre. No podrá decir «escrita a mano».

## 1. El agente

- Un agente nuevo (`general-purpose`), sin el contexto de esta sesión. Escribe todo en `probes/nivel_b/segunda_implementacion_2026-11-23/`.
- **Puede leer:** `probes/encargo_2026-11-23/metodo_nivel_b_para_agente.md`, que preparo con texto literal de la v7 (Método, construcción del Nivel B, las dos lecturas, las particiones y el bootstrap) sin ninguna tabla ni cifra de resultados; `probes/nivel_b/regla_borrador.md` y `probes/nivel_b/precisiones_regla_nivel_b_2026-11-05.md`; las carpetas `probes/activaciones/nivel_b_{qwen3_4b,olmo2_7b,llama31_8b,gemma3_4b}/` (`acts_*.npy`, `manifiesto.jsonl`, `meta.json`); y `probes/nivel_b/datos/pares_indice_principal.jsonl` y `exclusiones_nivel_b.json`.
- **No puede leer:** ningún `.py` de `probes/` fuera de su carpeta, `probes/referencia/`, `probes/nivel_b/resultados/`, `probes/intervencion/`, `probes/corrida_probe_*`, los `*.log` de `probes/nivel_b/`, `paper_adecuacion/`, `faithfulness/`, la bitácora ni los informes de resultados. Tampoco los `pyes_*.npy`, que no necesita.
- Debe escribir `resultados.json` y un `informe.md` con sus cifras y con cada decisión que el texto no fija (como hizo el agente del Nivel C) antes de que yo le muestre ninguna cifra de referencia. Al terminar, le pido la lista de archivos que abrió.

## 2. Qué calcula

Para Qwen3-4B, OLMo-2-7B, Llama-3.1-8B y Gemma-3-4B, sobre los 377 pares del lote principal:

- lectura (i): último token, capa elegida por validación cruzada anidada, semillas 0 a 4;
- lectura (ii): media sobre los tokens de Lean, capa fija ⌊2L/3⌋;
- en cada lectura, AUROC pareada de `full` y de `lean_only` y su brecha Δ, con intervalo del 95 % por bootstrap de orígenes;
- AUROC pareada: proporción de pares en que el miembro adecuado puntúa por encima del inadecuado, con empates en ½, promediada dentro de origen y luego sobre orígenes; particiones agrupadas por archivo fuente.

No calcula los controles, las permutaciones ni la intervención.

## 3. Comparación

Contra la Tabla `tab:b` de la v7 (`paper_adecuacion/v7_prosa/main_es.tex`), ocho filas: dos lecturas por cuatro modelos, tres cifras por fila.

- Tolerancia: 0.005 en AUROC(`full`), AUROC(`lean_only`) y Δ, la del protocolo.
- «Misma decisión»: el intervalo del 95 % de Δ cae del mismo lado del cero que en la tabla, o lo incluye en las dos.
- Se reporta cada diferencia, fila por fila, y si algún intervalo cambia de lado respecto del cero. Si alguna cifra sale de la tolerancia o cambia una decisión, va arriba del informe, tal cual.
- Las cifras de la tabla tienen tres decimales. Una diferencia de hasta 0.0005 puede ser solo redondeo, y se dice así.

## 4. Esqueleto para `probe.py`

Aparte, y sin cuerpo: `probes/probe_nivel_b_esqueleto.py`, con las firmas, docstrings y pruebas (con `raise NotImplementedError` o `pytest.skip`) de lo que le falta a `probe.py` para el Nivel B. Lo escribo yo, sin mirar el código del agente, a partir de lo que la bitácora del 22 nov ya identificó: AUROC pareada dentro del par con empates y promedio por origen, bootstrap de orígenes sin estratificar por clase, y particiones agrupadas por archivo mientras el estadístico agrupa por origen.

## 5. Lo que ya se vio antes de escribir esta regla

Yo vi la Tabla `tab:b` de la v7. El agente no la verá hasta haber escrito sus resultados.
