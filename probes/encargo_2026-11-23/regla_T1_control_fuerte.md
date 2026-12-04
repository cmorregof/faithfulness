# Regla T1. Control fuerte de la intervención del Nivel B

Fecha: 23 de noviembre de 2026. Encargo de Carlos Orrego-Franco del 23 nov. Se escribe antes de correr nada nuevo.

**Estatus.** Regla fijada de antemano y la misma para los cuatro modelos, pero sobre los mismos 377 pares, las mismas particiones y las mismas activaciones de las corridas anteriores. No es una réplica en datos nuevos, y el informe lo dirá así.

## 1. Qué se reutiliza sin cambios

- Guion `probes/intervencion/intercambio.py` (SHA-256 en la bitácora): la clase `Desplazar` (ganchos), `rutas`, la construcción del prompt, la pasada limpia y la lectura de P(Yes). No se edita. El código nuevo va en `probes/encargo_2026-11-23/control_fuerte.py`, que importa esas piezas.
- Los 377 pares (754 filas, 256 orígenes) del índice que usa `A.cargar_pares`, las cinco particiones por archivo fuente de `R.particiones(y, g, 0)` y las activaciones guardadas `completo`, `media_lean`.
- La operación: en los embeddings y en la salida de cada bloque menos el último, sumar a todos los tokens de Lean el múltiplo de la dirección que lleva su coordenada media al objetivo m + f·s·h, con f = 2, s = +1 en las filas inadecuadas y −1 en las adecuadas, y h la mitad de la distancia entre las medias de clase a lo largo de la diferencia de medias, por capa y partición (el mismo `H` de `paso_direcciones`). Todas las direcciones de esta regla usan ese mismo h.
- La lectura: P(Yes) = p(Yes) / (p(Yes) + p(No)) tras el prefijo de respuesta, y su AUROC pareada sobre los 377 pares, promediada dentro de origen y luego sobre los 256 orígenes. La caída de una condición es la AUROC de base menos la suya.

## 2. Condiciones por fila (1203)

1. `base` (sin ganchos) y `placebo` (f = 0 con la diferencia de medias).
2. `desp2_dm`: la dirección de diferencia de medias de la corrida publicada (u por capa y partición). Se recalcula en esta corrida para que todas las condiciones compartan el mismo ruido numérico.
3. **1a.** `desp2_azar_j`, j = 0 a 999. Dirección por capa: `np.random.default_rng(2000 + j).standard_normal((L1, D))`, llevada a norma uno capa por capa, la misma en las cinco particiones. Es la construcción de `intercambio.py`, así que j = 0 a 19 son exactamente las 20 direcciones del artículo.
4. **1b.** `desp2_barajada_b`, b = 0 a 199. Para cada b, `np.random.default_rng(900000 + b).random(377) < 0.5` decide, en el orden del índice de pares, qué pares intercambian sus papeles. Con esas etiquetas falsas y', en cada partición, se recalcula la dirección unitaria de la diferencia de medias (media de y' = 1 menos media de y' = 0) con las filas de entrenamiento, capa por capa, igual que `unitaria()`. Las filas de prueba se desplazan con s' tomado de y'. La magnitud es el h verdadero. Las particiones no cambian, porque intercambiar papeles dentro de un par no altera la composición de clases de ningún archivo fuente. La caída se mide con las etiquetas verdaderas.

Las semillas, las direcciones barajadas y la matriz de intercambios se guardan en `direcciones_cf.npz`.

**Por qué h verdadero y s' falso en 1b.** Así la única diferencia con `desp2_dm` es que la dirección y el signo salen de etiquetas sin información. Si se usara el h de las etiquetas falsas, el empujón sería más corto y el control más fácil de superar. Si Carlos prefiere s de las etiquetas verdaderas, lo cambia antes de aprobar.

## 3. Medidas

Para `desp2_dm`:

- caída, con intervalo del 95 % por remuestreo de los 256 orígenes (2000 réplicas, `default_rng(0)`, el mismo esquema de `paso_analizar`);
- distribución de las 1000 caídas al azar (media, desviación típica, percentiles 1, 5, 50, 95, 99 y máximo) y de las 200 barajadas (lo mismo);
- percentil empírico de la caída de `desp2_dm` dentro de cada distribución, (número de caídas menores) / N, y cuántas la igualan o la superan;
- valor p empírico (1 + número ≥) / (N + 1), solo descriptivo;
- caída menos la media de las 1000 al azar y caída menos la media de las 200 barajadas, con intervalo por remuestreo de orígenes;
- comprobación de reproducción: base y caída de `desp2_dm` frente a la Tabla `tab:bintervencion` (diferencia absoluta) y cuántas de las 20 direcciones j = 0 a 19 igualan o superan a la dirección en esta corrida, frente a 0, 0, 2 y 6 de 20 en el artículo.

## 4. Criterio

**Criterio nuevo.** Un modelo cumple si la caída de `desp2_dm` es estrictamente mayor que `np.quantile(caídas_azar, 0.99)` de las 1000 al azar y estrictamente mayor que `np.quantile(caídas_barajadas, 0.99)` de las 200 barajadas (cuantil lineal de numpy, el que viene por defecto).

**Criterio viejo, para comparar.** El intervalo del 95 % de la caída menos la media de las caídas al azar queda por encima de cero, ahora con la media de las 1000.

Los dos se reportan en los cuatro modelos, cumplan o no.

## 5. 1c. Ablación sobre el mismo eje

No se corre. La condición `borrar_sonda` de `intercambio.py` ya es esa ablación: lleva a g, la coordenada media común de entrenamiento a lo largo de la diferencia de medias, la coordenada media sobre los tokens de Lean de todas las filas, en los embeddings y en cada bloque menos el último. Es el mismo eje y son las mismas capas que mueve el desplazamiento, y se comparó con 10 direcciones al azar. Sus cifras están en `probes/intervencion/resultados_s5/<modelo>/s5.json`, clave `borrar`, y en la columna «media común, menos azar» de la Tabla `tab:bsecundarios` de la v7. El informe las reproduce y señala qué frases de Limitaciones y de Trabajo futuro quedan desmentidas. Si Carlos quiere además compararla con las 1000 direcciones, eso duplica el cómputo de 1a y requiere otra regla.

## 6. Ejecución

- Orden: Qwen3-4B y OLMo-2-7B primero, después Llama-3.1-8B y Gemma-3-4B. Se reporta el tiempo de cada modelo antes de seguir con los dos últimos.
- Antes de la corrida completa, un humo de 4 pares por modelo, como en S5: comprueba los ganchos, que la base reproduzca el P(Yes) guardado y que la coordenada limpia reproduzca la guardada, con los umbrales de `replica_s5.py`. En el humo de Qwen3-4B se cronometran lotes de 4, 8, 16 y 32 condiciones por pasada y se fija el más rápido que quepa en memoria. Ese lote se anota en la bitácora antes de la corrida completa y es el mismo para todas las condiciones de un modelo. El humo no mira la AUROC de ninguna condición.
- Hardware: este Mac (Apple M5, MPS, bfloat16), salvo que Carlos decida otra máquina antes de correr. La máquina no cambia ningún parámetro de esta regla.
- La corrida se puede cortar y reanudar por filas, como `intercambio.py`.

## 7. Lo que no se hará

No se cambian f, las capas, el número de direcciones, las semillas, la magnitud ni el criterio después de ver una caída. No se descarta ninguna dirección. Cualquier análisis añadido se rotula como posterior a esta regla.

## 8. Lo que ya se vio antes de escribir esta regla

La v7 completa en las secciones de la intervención, del Nivel B y del protocolo, con sus tablas. De `s5.json` de los cuatro modelos, solo la clave `borrar` y el campo `criterio_principal_cumplido`, para responder 1c. De `corrida.json` de Qwen3-4B, los tiempos y el movimiento medio del margen por condición: el placebo mueve el margen logit 0,199, las 20 al azar entre 0,23 y 0,26 y la diferencia de medias 0,320. Los tiempos por fila de `noche_s5.log` y `replica_s5.log`.
