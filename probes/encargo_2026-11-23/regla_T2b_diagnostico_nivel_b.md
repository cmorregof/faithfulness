# Regla T2b. Diagnóstico de las diferencias entre la segunda implementación y la Tabla del Nivel B

Fecha: 23 de noviembre de 2026. Se escribe antes de correr nada.

**Estatus.** Diagnóstico, no verificación. Ya se vieron las cifras de las dos implementaciones y el código de referencia, así que esto no es independiente y no se citará como tal. Sirve para saber qué corregir en el artículo.

## 1. Qué se sabe

- Lectura (ii): la referencia (`nivel_b/analizar_pares.py`, líneas 238-243, y `referencia/probe_referencia.tarea_probe`) elige la capa por validación anidada también en `media_lean`. El agente, como dice el Método, usó la capa fija ⌊2L/3⌋.
- Lectura (i): la referencia toma como candidatas todas las capas, incluidos los embeddings (índice 0). El agente tomó de la 1 a la L. Ambas eligen con la AUROC ordinaria interna y, en caso de empate, la capa más baja.

## 2. Qué se corre

Una copia del guion del agente, `nivel_b_segunda.py`, en `encargo_2026-11-23/t2b/`. El original no se toca. La copia lleva solo dos opciones nuevas:

- (a) lectura (ii) con la capa elegida por validación anidada entre los índices 0 a L, sobre `media_lean`;
- (b) lectura (i) con el índice 0 entre las candidatas.

Todo lo demás queda igual: particiones, semillas 0 a 4, solver, promedio de probabilidades y bootstrap de 2000 orígenes con semilla 0. Corre en CPU con 2 procesos y 2 hilos, con `nice`, al lado de T1.

## 3. Lectura

- Si (a) reproduce la segunda lectura de la Tabla `tab:b` dentro de 0.005, queda confirmado que esas cifras usan capa elegida y no capa fija.
- Si (b) reproduce la lectura (i) de OLMo-2 y Gemma-3 dentro de 0.005, la diferencia venía de excluir los embeddings. Si no, se reporta como diferencia sin explicar.
- Se reportan las 24 cifras de cada variante frente a la tabla, como en T2.

## 4. Lo que no decide

No decide si el artículo corrige el Método o las cifras. Eso lo decide Carlos.
