# Nivel B, segunda lectura con capa fija: cifra vieja, cifra nueva y dónde aparece

24 de noviembre de 2026. Regla T5 (`regla_T5_recalculo_capa_fija.md`, cc3900bf…) y diagnóstico T5b (`regla_T5b_diagnostico_olmo.md`, 5674acbd…). Carlos eligió el ajuste convergido el mismo día («Ajuste convergido»). No se tocó `v6_retorica/` ni `v7_prosa/`.

## De dónde sale cada columna

- **Vieja.** La cifra de la v7: segunda lectura (media sobre los tokens de Lean) con la capa elegida por validación anidada, el código de referencia y el ajuste con tolerancia por defecto. Queda como análisis de sensibilidad.
- **Nueva.** Capa fija ⌊2L/3⌋, como dice el Método: índice 24 de 36 en Qwen3-4B, 21 de 32 en OLMo-2 y en Llama-3.1, y 22 de 34 en Gemma-3. El ajuste de la referencia va llevado a convergencia (lbfgs con tolerancia 1e-10, float64). Coincide con la segunda implementación (T2) a cuatro decimales en el panel.
  - Archivos: `t5b/resultados.json` (panel) y `t5/convergido/resultados.json` (márgenes, sin C2 y por familia).
  - Puntajes por fila: `t5b/puntajes_<modelo>_convergido.npz` (sonda) y `t5/puntajes_<modelo>.npz` (controles).
- **T5.** La capa fija con el ajuste de la referencia tal cual. Solo se da para el panel, como segunda sensibilidad.

Las líneas son de `paper_adecuacion/v7_prosa/main_es.tex` y `main_en.tex` tal como están hoy.

## 1. Panel de abajo de la Tabla `tab:b` (ES 535-538, EN 516-519)

| Modelo | Cifra | Vieja | Nueva | T5 |
|---|---|---|---|---|
| Qwen3-4B | full | 0.944 | 0.926 | 0.926 |
| | lean_only | 0.780 | 0.764 | 0.761 |
| | Δ | +0.164 [+0.120, +0.210] | +0.162 [+0.113, +0.213] | +0.165 |
| OLMo-2-7B | full | 0.859 | 0.873 | 0.863 |
| | lean_only | 0.775 | 0.732 | 0.725 |
| | Δ | +0.084 [+0.039, +0.129] | +0.141 [+0.094, +0.188] | +0.139 |
| Llama-3.1-8B | full | 0.902 | 0.906 | 0.903 |
| | lean_only | 0.768 | 0.762 | 0.761 |
| | Δ | +0.135 [+0.090, +0.180] | +0.145 [+0.094, +0.193] | +0.143 |
| Gemma-3-4B | full | 0.895 | 0.902 | 0.897 |
| | lean_only | 0.777 | 0.754 | 0.754 |
| | Δ | +0.117 [+0.072, +0.162] | +0.148 [+0.104, +0.195] | +0.144 |

## 2. Tabla `tab:bcontroles2` (ES 614-617, EN 592-595)

La primera columna es la AUROC de full. Las demás son full menos el control, con su IC 95 %. Los controles no dependen de la capa, y sus AUROC no cambian: n-gramas 0.729, superficie cruzada 0.688 y combinado 0.787 (pie de la tabla, ES 606 y EN 584).

| Modelo | Columna | Vieja | Nueva |
|---|---|---|---|
| Qwen3-4B | AUROC | 0.944 | 0.926 |
| | n-gramas | +0.216 [+0.166, +0.266] | +0.197 [+0.146, +0.248] |
| | superficie cruzada | +0.256 [+0.204, +0.310] | +0.237 [+0.184, +0.291] |
| | P(Yes) | +0.105 [+0.070, +0.142] | +0.087 [+0.049, +0.125] |
| | combinado | +0.157 [+0.111, +0.203] | +0.139 [+0.092, +0.184] |
| OLMo-2-7B | AUROC | 0.859 | 0.873 |
| | n-gramas | +0.131 [+0.082, +0.182] | +0.145 [+0.094, +0.195] |
| | superficie cruzada | +0.171 [+0.114, +0.229] | +0.185 [+0.128, +0.241] |
| | P(Yes) | +0.134 [+0.086, +0.187] | +0.147 [+0.094, +0.200] |
| | combinado | +0.072 [+0.023, +0.123] | +0.086 [+0.041, +0.131] |
| Llama-3.1-8B | AUROC | 0.902 | 0.906 |
| | n-gramas | +0.174 [+0.123, +0.227] | +0.178 [+0.123, +0.232] |
| | superficie cruzada | +0.214 [+0.159, +0.266] | +0.218 [+0.161, +0.271] |
| | P(Yes) | +0.174 [+0.129, +0.218] | +0.178 [+0.130, +0.224] |
| | combinado | +0.115 [+0.068, +0.164] | +0.119 [+0.068, +0.172] |
| Gemma-3-4B | AUROC | 0.895 | 0.902 |
| | n-gramas | +0.166 [+0.113, +0.215] | +0.174 [+0.125, +0.221] |
| | superficie cruzada | +0.206 [+0.154, +0.259] | +0.214 [+0.159, +0.269] |
| | P(Yes) | +0.335 [+0.275, +0.392] | +0.343 [+0.285, +0.397] |
| | combinado | +0.107 [+0.061, +0.152] | +0.115 [+0.070, +0.158] |

## 3. Cifras y afirmaciones en el texto

| Dónde | Dice hoy | Con capa fija | ¿Cambia la frase? |
|---|---|---|---|
| ES 581-583, EN 561-563, «La segunda lectura» | la brecha es positiva en los cuatro modelos | sigue positiva en los cuatro, con todos los intervalos por encima de cero | no |
| ES 583, EN 563 | «La menor es la de OLMo-2, +0.084 [0.039, 0.129]» | sigue siendo la de OLMo-2: +0.141 [0.094, 0.188] | sí, la cifra |
| ES 586, EN 566 | lean_only «mucho más alto (0.77 a 0.78)» | 0.73 a 0.76 | sí, la cifra |
| ES 587, EN 566 | «Una sonda que lee solo el código de Lean y llega a 0.78» | llega a 0.76 (Qwen3-4B) | sí, la cifra; ver la nota 1 |
| ES 587-588, EN 567 | queda por encima de la línea de base de n-gramas (0.729) | sigue por encima en los cuatro, pero en OLMo-2 por muy poco (0.732) | ver la nota 1 |
| ES 591-595, EN 571-574 | full supera n-gramas, superficie cruzada y P(Yes) en los cuatro modelos, con intervalos por encima de cero | sigue igual en los cuatro | no |
| ES 595, EN 574 | margen menor sobre P(Yes): Qwen3-4B, +0.105 [0.070, 0.142] | sigue siendo Qwen3-4B: +0.087 [0.049, 0.125] | sí, la cifra |
| ES 599-600, EN 577-578 | supera al combinado en los cuatro; margen menor +0.072 [0.023, 0.123], en OLMo-2 | sigue en los cuatro; el margen menor sigue siendo el de OLMo-2: +0.086 [0.041, 0.131] | sí, la cifra |
| ES 602, EN 580 | los márgenes se mantienen en los 309 pares sin C2 | se mantienen: los 16 márgenes sin C2 quedan con el intervalo por encima de cero | no |

**Nota 1.** OLMo-2 tiene lean_only 0.732 [0.684, 0.779], prácticamente igual a la línea de base de n-gramas (0.729). La frase habla de la sonda que «llega a» la cifra más alta, así que sigue siendo cierta con 0.76. Lo que ya no vale es leer el rango entero como «por encima» de los n-gramas.

**Nota 2.** Δ y full se mueven en sentidos distintos según el modelo. En Qwen3-4B, full baja de 0.944 a 0.926 y Δ queda casi igual, porque lean_only también baja. En OLMo-2 y Gemma-3, lean_only baja más que full y Δ sube. Ninguna decisión ni ninguna comparación del texto cambia de signo.

## 4. Lo que no cambia

- **Figura `fig:b`.** `paper_adecuacion/figuras.py`, `fig_nivel_b`, grafica `central` (último token), la superficie cruzada y P(Yes), todo en el último token. No usa la segunda lectura, así que no cambia.
- **Tabla `tab:b` arriba, Tablas `tab:bcontroles`, `tab:bfam`, `tab:sec-b` y `tab:sec-sinpregunta`.** Son del último token.
- **Método, ES 200 y EN 191.** Ya dice capa fija. Con estas cifras, el Método y la tabla quedan de acuerdo.
- **Pies de tabla con los controles** (0.729, 0.688, 0.787). No dependen de la capa.

## 5. Por familia (no aparece en la v7)

Están en `t5/convergido/resultados.json` (familias A y B, C2, C3 y sin C2), por si se quieren citar. La v7 no da la segunda lectura por familia.
