# Regla T1b. Diagnóstico de la caída de Qwen3-4B: +0.174 en T1 frente a +0.149 en el artículo

Fecha: 26 de noviembre de 2026. Pedido de Carlos («Write the rule»). Se escribe antes de correr nada.

**Estatus.** Diagnóstico, no verificación. Ya se conocen las cifras de las dos corridas y el código de las dos. Sirve para explicar la diferencia en el informe de T1 y para que Carlos decida qué cifra va al artículo. No cambia el resultado ni el criterio de T1.

## 1. Qué se sabe

- **Las cifras.** En `tab:bintervencion` (corrida S5, 11 y 12 nov), Qwen3-4B da base 0.838, AUROC con la diferencia de medias 0.688 y caída +0.149 [0.110, 0.188]. En T1 (`control_fuerte/qwen3_4b/t1.json`, 26 nov) da base 0.840, AUROC 0.666 y caída +0.174 [0.131, 0.214]. La base se mueve 0.002. Casi toda la diferencia está en la condición con la dirección, que baja 0.022.
- **Lo que comparten.** Las dos corridas leen la misma dirección y el mismo h (`resultados_s5/qwen3_4b/direcciones.npz`, `U[0]` y `H`), los mismos 377 pares y las mismas particiones. T1 comprueba que sus 20 primeras direcciones al azar son idénticas a las de S5. La operación y la lectura de P(Yes) son las mismas en el código.
- **Lo que difiere en el código y en los metadatos.**
  - **El lote.** S5 pasó las condiciones de a 4 por la GPU, y T1 de a 32. En S5 el primer lote de cada fila es base, placebo, `desp2_sonda` y `desp2_solo_lean`. En T1 es base, placebo, `desp2_dm` y las direcciones al azar 000 a 028. En bfloat16 sobre MPS, el tamaño del lote puede cambiar el resultado de cada fila.
  - **El objetivo del desplazamiento.** S5 calcula la coordenada limpia m en torch, sobre el dispositivo. T1 la calcula en numpy, en la CPU, con `U` llevado a float32.
  - **El orden de las filas.** S5 las recorre en el orden del índice. T1 las recorre por partición y vacía la caché de MPS después de cada fila.
  - **El entorno.** No sé si las versiones de torch, transformers o macOS cambiaron entre el 11 y el 23 de noviembre.
- **El ruido de los ganchos.** En S5, el placebo (ganchos puestos, desplazamiento nulo) movió el margen logit 0.199 en promedio, frente a 0.320 de la dirección. Así que cada condición con ganchos lleva un ruido numérico por fila del mismo orden que el efecto.

## 2. Qué se corre

Un guion nuevo, `encargo_2026-11-23/t1b/diagnostico_qwen.py`. No modifica ningún archivo existente, ni de S5 ni de T1. Los pasos 1 a 3 corren en CPU con `nice` y pueden ir junto a la corrida de OLMo-2. El paso 4 usa la GPU.

1. **El análisis.** Las fórmulas de `control_fuerte.paso_analizar` se aplican al `pyes.npy` de S5 en base, placebo, `desp2_sonda` y `desp2_azar_00` a `19`. Deben dar, a tres decimales, 0.838, 0.688, +0.149, y +0.005 y +0.068 para la media y el máximo de las 20 al azar. Si no los dan, la diferencia está en el análisis.
2. **Por fila, en las 23 condiciones comunes** (base, placebo, dirección y las 20 al azar):
   - AUROC pareada en cada corrida y su diferencia;
   - diferencia de P(Yes) normalizado entre corridas, fila por fila (mediana y máximo del valor absoluto) y correlación de Spearman;
   - lo mismo para el margen logit;
   - el movimiento medio del margen del placebo frente a la base en T1, junto al 0.199 de S5;
   - el lugar de la dirección entre las 23 condiciones según el valor absoluto de su diferencia de AUROC;
   - por origen: la diferencia entre corridas de la contribución de cada uno de los 256 orígenes a la caída, los 10 orígenes que más aportan y qué fracción de la brecha de 0.025 explican.
3. **El entorno, solo lectura.** Las versiones actuales de torch, transformers, accelerate, numpy y tokenizers en `biblioteca/.venv`, con la fecha de modificación de su `dist-info`. Si alguna cambió entre el 11 nov a las 23:45 y el 23 nov a las 08:30, se dice cuál. También la versión de macOS y la fecha de la última actualización del sistema (`softwareupdate --history`). Se buscan versiones en `noche_s5.log` y en los registros de T1, por si alguna quedó escrita.
4. **Con el modelo, en la GPU.** Corre después de que termine OLMo-2 y antes de lanzar Llama-3.1 y Gemma-3, nunca a la vez que otra corrida en la GPU. Es Qwen3-4B en las 754 filas, con una pasada limpia por fila y tres agrupaciones:
   - **(a) como S5:** lote de 4 con base, placebo, `desp2_sonda` y `desp2_solo_lean`, y el objetivo calculado en torch sobre el dispositivo, como en `intercambio.py`;
   - **(b) como T1:** lote de 32 con base, placebo, `desp2_dm` y al azar 000 a 028, con `Corredor.lotes` de `control_fuerte.py`;
   - **(c) de a una:** base y dirección, cada una sola en su pasada.

   Son 38 condiciones por fila. Con los tiempos de T1 (0.17 a 0.18 s por condición), unas 1.5 a 2 h. Antes de la corrida completa, un humo de 4 pares comprueba los ganchos y que (b) reproduzca las filas guardadas de T1. Se reportan la base, la AUROC con la dirección y la caída en (a), (b) y (c), y la diferencia por fila de (a) con S5 y de (b) con T1.

## 3. Lectura

Se fija ahora. «Reproduce» quiere decir que la AUROC con la dirección queda a 0.005 o menos de la guardada, y que la mediana por fila de la diferencia absoluta de P(Yes) normalizado es 0.005 o menos.

- **Paso 1.** Si no reproduce las cifras de S5, la causa está en el análisis. Se reporta y no se corre el paso 4 sin consultar.
- **Paso 2.** Es descriptivo. Si la diferencia de la dirección cae dentro del rango de las otras 22 condiciones, el informe dirá que es del tamaño de la variación entre corridas que muestran las demás. Si las supera a todas, dirá que es mayor que esa variación.
- **Paso 4:**
  - Si (a) reproduce S5 y (b) reproduce T1, la causa es el tamaño y la composición del lote. Es una diferencia numérica, y la caída de Qwen3-4B depende de ella en unos 0.025. Se dan las tres caídas, (c) incluida.
  - Si (b) reproduce T1 y (a) no reproduce S5, algo cambió en el entorno entre el 11 y el 23 de noviembre. El paso 3 dice qué, si lo encuentra. Si no lo encuentra, la diferencia queda sin explicar.
  - Si (b) no reproduce T1, MPS no da el mismo resultado de una corrida a otra con el mismo lote. Se reporta la dispersión entre (a), (b), (c) y las dos corridas guardadas.
- En todos los casos se reportan las cifras de los pasos 1, 2 y 4, y si T1 sigue cumpliendo el criterio nuevo con cada caída. Ese criterio no se vuelve a decidir: su resultado es el de `t1.json`.

## 4. Lo que no decide

- No cambia `t1.json`, el criterio de T1, la v7 ni `v6_retorica`. Qué caída va al artículo y cómo se dice lo decide Carlos.
- Solo cubre Qwen3-4B. Si OLMo-2, Llama-3.1 o Gemma-3 tampoco reproducen su fila de `tab:bintervencion`, aplicarles estos pasos necesita una enmienda o una regla nueva.
- No toca la corrida de OLMo-2 ni retrasa su cola. Lanzar el paso 4 retrasa unas 2 h el comienzo de Llama-3.1 y Gemma-3, que de todos modos esperan el visto bueno de Carlos.

## 5. Lo que ya se vio antes de escribir esta regla

- `control_fuerte/qwen3_4b/t1.json` completo, `humo.json` y `corrida.json` de T1.
- La v7 (`tab:bintervencion` y su texto).
- De S5 en Qwen3-4B: `corrida.json` (lote, tiempos, comprobaciones y movimiento medio del margen por condición) y `condiciones.json`. De `s5.json`, las claves `borrar` y `criterio_principal_cumplido`, y las cifras que la v7 ya publica.
- El código de `intercambio.py` y de `control_fuerte.py`.
- No he abierto el `pyes.npy` de S5 ni ninguna cifra por fila de S5.
