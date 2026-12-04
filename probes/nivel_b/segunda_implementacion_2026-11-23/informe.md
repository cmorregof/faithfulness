# Nivel B: segunda implementación independiente (23 nov 2026)

Este informe documenta una reimplementación del análisis pareado del Nivel B. La escribí a partir del extracto del método (`encargo_2026-11-23/metodo_nivel_b_para_agente.md`), de la regla (`regla_borrador.md`) y de sus precisiones (`precisiones_regla_nivel_b_2026-11-05.md`). No abrí ningún código de referencia ni ningún resultado publicado, así que no comparo con ninguna cifra previa.

Archivos de esta carpeta:
- `nivel_b_segunda.py`: el código completo.
- `resultados.json`: las cifras, con sus IC y las capas elegidas en la lectura (i).
- `puntajes_<modelo>_<lectura>.npz`: las puntuaciones por fila.
- `parciales/`: un `.npz` por modelo, lectura, variante y semilla, con las puntuaciones out-of-fold, las capas elegidas y la matriz de AUROC interna por pliegue y capa.
- `prueba/`: la corrida de prueba de punta a punta.
- `corrida.log` e `inicio_corrida.txt`: la bitácora de la corrida.

## Diseño implementado

**Datos.** Las filas son los dos miembros de cada uno de los 377 pares del índice principal. El fiel recibe y = 1 y el infiel, y = 0. Los 256 originales sin editar no entran. Antes de calcular nada, el código comprueba que haya 754 filas, 377 pares, 256 orígenes y 189 archivos fuente, y que cada par tenga un fiel y un infiel del mismo origen y archivo. Las cuatro cifras cuadran. También comprueba, en los cuatro modelos, que cada fila del índice coincida con su fila del manifiesto en rol, etiqueta y ausencia de truncado.

**Sonda.** Cada sonda es un `StandardScaler` ajustado solo con las filas de entrenamiento, seguido de una regresión logística L2 con C = 1 e intercepto sin penalizar. Cada variante tiene su propia sonda. Las particiones son las mismas para `completo` (full) y `solo_lean` (lean_only), y también para los cuatro modelos, porque dependen solo de las etiquetas, los archivos y la semilla.

**Lectura (i).** Toma la posición `ultimo`. La capa se elige por validación cruzada anidada entre las capas 1 a L.
- Partición externa: 5 pliegues estratificados por etiqueta y agrupados por archivo fuente.
- Partición interna: dentro de cada entrenamiento externo, otros 5 pliegues con la misma estructura. Para cada capa candidata se obtienen puntuaciones out-of-fold internas y se calcula su AUROC.
- Ajuste final: gana la capa con mayor AUROC interna, y con ella se ajusta la sonda sobre todo el entrenamiento externo y se puntúa el pliegue de prueba.

La elección es independiente para cada variante, semilla y pliegue externo. Así salen 25 elecciones por variante y modelo.

**Lectura (ii).** Toma la posición `media_lean` en la capa fija ⌊2L/3⌋, con los mismos pliegues externos.

**Semillas y puntuación.** Todo se repite con las semillas 0 a 4. La puntuación de una fila es la media de sus cinco probabilidades out-of-fold.

**Estadístico.** Para cada par, w = 1 si el fiel puntúa más que el infiel, ½ si empatan y 0 si no. La AUROC pareada promedia w dentro de cada origen y después sobre los 256 orígenes. Δ = AUROC(full) − AUROC(lean_only). Cada IC 95 % sale de 2000 remuestreos de orígenes con reemplazo, por el método de percentiles. En cada remuestreo se usan los mismos orígenes para full y para lean_only, así que el IC de Δ respeta el emparejamiento.

| Modelo | L | Capa (ii) |
|---|---:|---:|
| Qwen3-4B | 36 | 24 |
| OLMo-2-7B | 32 | 21 |
| Llama-3.1-8B | 32 | 21 |
| Gemma-3-4B | 34 | 22 |

## Resultados

Las cifras van con cuatro decimales e IC 95 % por bootstrap de orígenes. No hubo ningún par empatado en ninguna combinación.

| Modelo | Lectura | AUROC full [IC] | AUROC lean_only [IC] | Δ [IC] |
|---|---|---|---|---|
| Qwen3-4B | (i) último, CV | 0.8047 [0.7617, 0.8438] | 0.5840 [0.5312, 0.6387] | 0.2207 [0.1484, 0.2833] |
| Qwen3-4B | (ii) media Lean, capa 24 | 0.9258 [0.8984, 0.9531] | 0.7637 [0.7188, 0.8105] | 0.1621 [0.1133, 0.2129] |
| OLMo-2-7B | (i) último, CV | 0.7578 [0.7109, 0.8027] | 0.6543 [0.6035, 0.7031] | 0.1035 [0.0430, 0.1641] |
| OLMo-2-7B | (ii) media Lean, capa 21 | 0.8730 [0.8359, 0.9062] | 0.7324 [0.6875, 0.7773] | 0.1406 [0.0957, 0.1875] |
| Llama-3.1-8B | (i) último, CV | 0.7656 [0.7227, 0.8086] | 0.6816 [0.6328, 0.7305] | 0.0840 [0.0234, 0.1445] |
| Llama-3.1-8B | (ii) media Lean, capa 21 | 0.9062 [0.8750, 0.9355] | 0.7617 [0.7148, 0.8066] | 0.1445 [0.0976, 0.1934] |
| Gemma-3-4B | (i) último, CV | 0.6895 [0.6406, 0.7363] | 0.6406 [0.5879, 0.6915] | 0.0488 [−0.0176, 0.1133] |
| Gemma-3-4B | (ii) media Lean, capa 22 | 0.9023 [0.8710, 0.9297] | 0.7539 [0.7090, 0.7988] | 0.1484 [0.1035, 0.1914] |

En siete de las ocho combinaciones, el IC de Δ queda entero por encima de cero. La excepción es Gemma-3-4B en la lectura (i), cuyo IC incluye el cero. En la lectura (ii), Δ cae entre 0.14 y 0.16 en los cuatro modelos. En cambio, en la lectura (i) va de 0.05 a 0.22 según el modelo. Por otra parte, lean_only nunca baja de 0.58, así que el Lean solo ya separa buena parte de los pares.

**Capas elegidas en la lectura (i).** Se dan como capa: veces, sobre 25 elecciones por variante. La lista completa por semilla y pliegue está en `resultados.json`.
- Qwen3-4B. Full: 24 ×14, 23 ×5, 36 ×5, 27 ×1. Lean_only: 22 ×8, 36 ×3 y nueve capas más entre 15 y 35.
- OLMo-2-7B. Full: 26 ×5, 17 ×4, 24 ×4, 23 ×3, 30 ×2, 31 ×2 y una vez cada una 18, 19, 20, 22 y 25. Lean_only: muy dispersa entre 6 y 30, con 10 ×5 y 16 ×4 como las más frecuentes.
- Llama-3.1-8B. Full: 18 ×7, 31 ×7, 19 ×3, 32 ×2 y otras seis capas una vez. Lean_only: 8 ×7, 17 ×4, 22 ×3 y el resto disperso entre 5 y 26.
- Gemma-3-4B. Full: 31 ×9, 30 ×4, 29 ×3, 18 ×2, 32 ×2, 34 ×2 y una vez cada una 11, 27 y 28. Lean_only: 11 ×9, 10 ×5, 33 ×4, 13 ×2 y una vez cada una 1, 8, 9, 26 y 30.

La selección es inestable entre pliegues, sobre todo en lean_only. Eso es lo esperable cuando las AUROC internas de muchas capas están cerca unas de otras.

## Tiempo de cómputo

Todo corrió en CPU, con 4 procesos y 2 hilos de BLAS cada uno. No usé GPU ni MPS.
- **Prueba de punta a punta** (`prueba/`): 3 capas candidatas (1, ⌊L/2⌋ y L), semilla 0, los cuatro modelos y las dos lecturas. Tardó 172 s de reloj.
- **Corrida completa**: empezó el 23 nov a las 08:43:46 −05 y terminó hacia las 09:20. Fueron **2172 s de reloj (36 min 12 s)** y 8487 s sumando el tiempo de cada trabajo. La lectura (ii) tarda alrededor de 1 s por trabajo.

Durante los primeros diez minutos, la carga de la máquina rondaba 75 por otros procesos ajenos a esta corrida. Por eso los trabajos de OLMo de esa ventana tardaron unos 600 s, frente a unos 140 s después. El tiempo de reloj, entonces, no sirve como medida limpia de rendimiento.

## Decisiones que el texto no fijaba

1. **Identificación de filas.** El campo `id` del índice es la fila del manifiesto y de los `.npy`. Lo comprobé en los cuatro modelos. En cada uno, `idx == id` en el manifiesto y el rol, la regla, la fuente, el `grupo` y la etiqueta coinciden con el índice. Los `.npy` tienen forma (1086, L+1, d).
2. **Pares, orígenes y archivos.**
   - El par es el campo `par`.
   - El origen es `id_origen`. Corresponde uno a uno con `grupo`, el hash del enunciado normalizado.
   - El archivo fuente es `archivo`.

   Cada origen vive en un solo archivo, y los dos miembros de un par comparten origen y archivo.
3. **Etiqueta.** y = 1 para `rol = fiel` (tag `compile_right_is_right`) y y = 0 para `rol = infiel`. Hice caso omiso del campo `etiqueta` de `meta.json`, que describe CriticLeanBench y parece heredado del extractor del Nivel A. El campo `etiqueta` del manifiesto coincide con mi y en las 754 filas.
4. **Originales y exclusiones.** Los originales no entrenan ni se puntúan. Uso el índice principal tal cual, porque ya aplica las exclusiones. Comprobé que ninguno de los 31 pares excluidos aparece en él y que 408 − 31 = 377. Los pares 4, 45, 56 y 203, marcados como «sensibilidad», sí están en el principal, como dicen las precisiones.
5. **L y numeración de capas.** L = `n_capas_mas_embeddings` − 1. El índice 0 del eje de capas son los embeddings, y el índice ℓ es la salida del bloque ℓ. Con esto, la capa fija de OLMo-2 sale 21 de 32, como dice el método.
6. **Capas candidatas en (i).** Uso de la 1 a la L y excluyo los embeddings, porque no son salida de ningún bloque.
7. **Particiones externas.** `StratifiedGroupKFold(n_splits=5, shuffle=True, random_state=semilla)`, con grupos por archivo y estratificación por etiqueta. Como cada par cae entero en un archivo, cada pliegue de prueba contiene pares completos.
8. **Particiones internas.** La misma clase con la misma semilla, aplicada a las filas del entrenamiento externo y agrupada por archivo.
9. **Criterio interno de selección de capa.** Uso la AUROC ordinaria, no pareada (`roc_auc_score`), sobre las puntuaciones out-of-fold internas de todas las filas del entrenamiento externo, juntadas en un solo vector. La regla pide «criterio AUROC interno ... como en el Nivel A», y en el Nivel A la AUROC no es pareada. Si hay empate exacto, gana la capa más baja.
10. **Escala que se promedia entre semillas.** Promedio la probabilidad, σ(logit), y no el logit. Los `.npz` guardan también la media de los logits (`*_logit_medio`), pero no la analicé, porque el encargo no pedía nada más. Había un riesgo con esta escala: σ satura en 1.0 en float64 cuando el logit pasa de unos 37, y eso podría crear empates. No se produjo ninguno.
11. **Cálculo de la regresión.** Con n ≈ 600 filas y d de 2560 a 4096 dimensiones, el w óptimo vive en el espacio de filas de la matriz estandarizada Z. Por eso resuelvo el problema equivalente sobre F = U√S, con ZZᵀ = USUᵀ. Uso `LogisticRegression(C=1, solver="newton-cholesky", tol=1e-10)` y luego recupero w = ZᵀUS^(−1/2)β. Es el mismo óptimo que `LogisticRegression(C=1)` sobre Z, porque la penalización y el intercepto son los mismos. Lo comprobé contra lbfgs con tol 1e-10 en dos capas de Llama: la diferencia máxima en los logits de prueba fue de 1e-4, sobre logits de magnitud cercana a 20. Lo hice así por tiempo: lbfgs sobre Z tardaba unos 2 a 4 s por ajuste, y la corrida necesita unos 34 000 ajustes.
12. **Precisión numérica.** Las activaciones, en float16 o float32 según el modelo, se pasan a float32 al cargarlas y a float64 al estandarizar.
13. **Bootstrap.**
    - Generador: `np.random.default_rng(0)`, reiniciado para cada combinación de modelo y lectura. Como los orígenes van siempre en el mismo orden alfabético, las ocho combinaciones usan los mismos 2000 remuestreos.
    - Remuestreo: orígenes con reemplazo, de tamaño 256, sin estratificar. La estratificación por clase del Nivel A no aplica, porque cada origen aporta los dos roles.
    - IC: percentiles 2.5 y 97.5 con `np.percentile`, que interpola linealmente.
14. **Identificador de fila en los `.npz`.** Cada archivo guarda `id_fila` (el `id` del índice, que es la fila del manifiesto) e `id_candidato`. Además guarda `par`, `origen`, `archivo` y `etiqueta`, y las puntuaciones `full` y `lean_only`.
15. **Truncado.** Ninguna de las 754 filas está truncada en `completo` ni en `solo_lean`, según el manifiesto. Tampoco hay ninguna con `mascara_por_prefijo`.

## Archivos que abrí o listé

Abiertos (lectura de contenido):
- `/Users/cmorregof/Personal/Proyecto Godel/probes/encargo_2026-11-23/metodo_nivel_b_para_agente.md`
- `/Users/cmorregof/Personal/Proyecto Godel/probes/nivel_b/regla_borrador.md`
- `/Users/cmorregof/Personal/Proyecto Godel/probes/nivel_b/precisiones_regla_nivel_b_2026-11-05.md`
- `/Users/cmorregof/Personal/Proyecto Godel/probes/nivel_b/datos/pares_indice_principal.jsonl`
- `/Users/cmorregof/Personal/Proyecto Godel/probes/nivel_b/datos/exclusiones_nivel_b.json`
- `probes/activaciones/nivel_b_{qwen3_4b,olmo2_7b,llama31_8b,gemma3_4b}/meta.json`: los cuatro. El de Qwen lo imprimí entero; los otros tres, solo por campos desde Python.
- `probes/activaciones/nivel_b_{...}/manifiesto.jsonl`: los cuatro.
- `probes/activaciones/nivel_b_{...}/acts_completo_ultimo.npy`, `acts_completo_media_lean.npy`, `acts_solo_lean_ultimo.npy` y `acts_solo_lean_media_lean.npy`: los cuatro modelos. Antes de la corrida usé además `acts_completo_ultimo.npy` y `acts_solo_lean_ultimo.npy` de Llama para medir tiempos y comprobar el solver.
- Mis propios archivos en `probes/nivel_b/segunda_implementacion_2026-11-23/`.

Listados (solo nombres, sin abrir):
- `ls -la` de `probes/activaciones/nivel_b_{qwen3_4b,olmo2_7b,llama31_8b,gemma3_4b}/`. El listado mostró los nombres de `pyes_*.npy`, `acts_nl_*`, `acts_solo_nl_*`, `hecho_*.npy` y `LISTO_PARA_PARES`, pero no abrí ninguno.
- `ls -la` de `probes/nivel_b/datos/`. Mostró `compuerta_superficie_certificados.json`, `pares_indice.jsonl`, `pares_indice_completo_vv.jsonl`, `pares_indice_sens_sin_dudosos.jsonl` y `pares_nivel_b.parquet`, pero no abrí ninguno.
- `ls` del primer nivel de `/Users/cmorregof/Personal/Proyecto Godel/`, solo nombres de carpetas, mientras buscaba un intérprete de Python con scikit-learn.

Otros:
- Probé qué intérpretes de Python tenían scikit-learn: los de Homebrew, `/usr/bin/python3` y `~/miniforge3`. Usé `~/miniforge3/bin/python`: Python 3.13.13, scikit-learn 1.9.0, NumPy 2.5.1.
- Usé `ps` y `uptime` solo para ver el número de hilos y la CPU de los procesos de mi corrida. Un `ps -A` filtrado por `spawn_main|nivel_b_segunda` devolvió solo mis procesos.
- Las instrucciones globales del usuario (`~/.claude/CLAUDE.md`) y su memoria (`MEMORY.md`) llegaron en el contexto de la sesión. No las abrí yo.
