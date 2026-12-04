# Regla T5. Recálculo con capa fija de todo lo del Nivel B que usa la segunda lectura

Fecha: 23 de noviembre de 2026. Pedido de Carlos del mismo día. Se escribe antes de correr y se corre cuando termine T2b.

## 1. Por qué

En el Nivel B, la segunda lectura (media sobre los tokens de Lean) se calculó con la capa elegida por validación anidada: `nivel_b/analizar_pares.py`, líneas 238-243, y `sin_pregunta/analisis_s2_s3.py`, función `puntajes_b`. El Método del artículo dice capa fija ⌊2L/3⌋. Se recalcula con capa fija, y las cifras actuales se conservan como análisis de sensibilidad.

## 2. Qué se recalcula

Para Qwen3-4B, OLMo-2-7B, Llama-3.1-8B y Gemma-3-4B, sobre los 377 pares:

1. **Panel de abajo de la Tabla `tab:b`.** AUROC pareada de `full` y de `lean_only` en `media_lean`, y Δ con su intervalo.
2. **Controles en la segunda lectura** (Tabla `tab:bcontroles2` y su texto): `full` en `media_lean` menos n-gramas, menos superficie cruzada, menos P(Yes) y menos el control combinado.
3. **Los mismos márgenes en los 309 pares sin C2**, y por familia (A, B, C2, C3), como en S3.
4. Toda otra cifra del artículo que salga de esos puntajes. La lista se arma buscando en la v7 cada cifra vieja.

## 3. Cómo

- Guion nuevo: `encargo_2026-11-23/t5/recalculo_capa_fija.py`. Importa sin cambios `analizar_pares` (`boot_p`, `rasgos_cruzados`, `cruzada`), `probe_referencia` (`acts`, `correr_condicion`, `puntajes`, `superficie`) y `analisis_s2_s3` (`datos_b`, `combinada`).
- La capa fija es el índice ⌊2(L1 − 1)/3⌋ de las activaciones, con el índice 0 para los embeddings, igual que `ablacion.py` y `prerregistro_v2_analisis.capa_fija_de`. Da 24 de 36 en Qwen3-4B, 21 de 32 en OLMo-2 y en Llama-3.1, y 22 de 34 en Gemma-3.
- A `correr_condicion` se le pasan las activaciones con solo esa capa. La selección anidada queda así trivial, y todo lo demás es el código de referencia: particiones por archivo fuente, semillas 0 a 4, solver, promedio de probabilidades y bootstrap de 2000 orígenes con semilla 0.
- Los controles no dependen de la capa y se recalculan con el mismo código de S3.
- Los puntajes por fila de la sonda y de todos los controles se guardan en `t5/puntajes_<modelo>.npz`.
- CPU, con `nice` y 2 procesos, al lado de T1.

## 4. Comprobaciones antes de escribir nada

- El panel recalculado debe coincidir dentro de 0.005 con la segunda implementación (T2, capa fija) en las 12 cifras. Si no coincide, se para y se reporta.
- Las AUROC de los controles deben reproducir las de S3 (n-gramas 0.729, superficie cruzada 0.688 y combinado 0.787 en todos los pares), porque no dependen de la capa. Si no las reproducen, se reporta antes de seguir.

## 5. Entrega

`encargo_2026-11-23/t5/cifras_capa_fija.md`: una fila por cifra, con la cifra vieja (capa elegida), la cifra nueva (capa fija), y la línea y la tabla de `main_es.tex` y de `main_en.tex` donde aparece. No se toca `v6_retorica/` ni `v7_prosa/`.

La figura del Nivel B (`figuras.py`, `fig_nivel_b`) solo grafica el último token, así que no cambia. Se comprueba y se dice.
