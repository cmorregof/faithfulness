# Método del Nivel B, extracto literal de la v7 del artículo (para la segunda implementación)

Texto copiado sin cambios de `main_es.tex` (v7, 23 nov 2026). Se quitaron las tablas, todas las frases que dan resultados y las referencias bibliográficas sueltas; cada corte se marca con [...]. `\vr{x}` es el nombre de una variante del prompt, `\D` es la brecha Δ.

## Método

**Sonda.** La sonda es el instrumento de medida, un clasificador lineal que intenta leer la etiqueta en las activaciones de un modelo que no modificamos. Para cada modelo, capa y variante del prompt leemos las activaciones del flujo residual del modelo congelado y ajustamos una regresión logística estandarizada ($C = 1$). Todas las puntuaciones son *out-of-fold*, con las particiones agrupadas de modo que ningún enunciado aparezca a ambos lados de una división. No se actualiza ningún peso del modelo.

**Variantes del prompt.** Las variantes del prompt deciden qué se le deja ver a la sonda. La sonda lee uno de cuatro prompts. \vr{full} contiene el enunciado, la formalización en Lean y la pregunta «Is this formalization faithful? Answer Yes or No.» \vr{lean\_only} es el mismo prompt sin el enunciado, y \vr{nl\_only} es el mismo sin el código de Lean. [...] Cada variante tiene su propia sonda [...].

(En los archivos de activaciones, `full` se llama `completo` y `lean_only` se llama `solo_lean`.)

**Lecturas.** Una lectura fija qué activaciones recibe la sonda, es decir, en qué token y en qué capa. Leemos las activaciones de dos maneras. La lectura (i) toma el último token del prompt, con la capa elegida por validación cruzada anidada. La lectura (ii) toma la media sobre los tokens de Lean en una capa fijada de antemano, $\lfloor 2L/3 \rfloor$. [...]

**Estadístico central.** Un solo número resume cada comparación. El estadístico central es la brecha $\D = \mathrm{AUROC}(\vr{full}) - \mathrm{AUROC}(\vr{lean\_only})$, que reportamos con un intervalo bootstrap del 95% sobre grupos. [...] En el Nivel B la AUROC es *pareada*. Es la probabilidad de que el miembro adecuado de un par puntúe por encima de su gemelo inadecuado, promediada dentro de cada origen y luego sobre los orígenes. El remuestreo sigue allí la misma estructura, de modo que el bootstrap remuestrea orígenes, las particiones se agrupan por archivo fuente y la prueba de permutación intercambia los papeles dentro de cada par.

**Estimación.** Cada puntuación se estima fuera de partición y cada intervalo remuestrea grupos. Usamos cinco particiones, estratificadas por etiqueta y agrupadas por enunciado normalizado, y repetimos todo el procedimiento con cinco semillas, de modo que la puntuación de una fila es la media de sus puntuaciones *out-of-fold* sobre las semillas. Los intervalos salen de 2000 remuestreos bootstrap de grupos, estratificados por clase. [...] En todo el texto, $L$ es el número de bloques del transformer, así que la capa fija es la 21 de 32 en OLMo-2.

(Este párrafo describe el procedimiento general, escrito para el Nivel A. Para el Nivel B rige el párrafo anterior: particiones agrupadas por archivo fuente, bootstrap de orígenes.)

## Nivel B: pares mínimos certificados por Lean

**Construcción.** Cada par reúne dos ediciones mínimas del mismo enunciado original en Lean, una adecuada y una inadecuada, bajo un mismo enunciado en lenguaje natural. Lean certifica la primera como equivalente al original y la segunda como no equivalente. La edición inadecuada se aplica sobre la adecuada, de modo que los dos miembros difieren solo en ella. Como el enunciado en lenguaje natural es idéntico en ambos, no puede separarlos, y la sonda \vr{nl\_only} da 0.500 por construcción, lo que sirve de comprobación del pipeline.

[...]

El lote principal tiene 377 pares de 256 orígenes en 189 archivos fuente, certificados con Lean 4.34.1. Los orígenes provienen de formal-conjectures (323 pares) y de FormalMATH-Lite (54 pares), tras las exclusiones fijadas antes de extraer cualquier activación. Lean había certificado 408 pares, y una revisión hecha por un modelo de lenguaje, no por una persona, retiró 31. [...]

Tomar el archivo fuente como unidad no cambia qué intervalos excluyen el cero. Las particiones se agrupan por archivo fuente, mientras que la AUROC pareada y el bootstrap toman el origen como unidad. [...]

## Modelos

Qwen3-4B, OLMo-2-7B, Llama-3.1-8B y Gemma-3-4B. Las activaciones ya están extraídas; el número de capas y la dimensión de cada modelo están en su `meta.json`.
