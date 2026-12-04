# Regla T5b. Diagnóstico de la diferencia entre T5 y T2 en OLMo-2 (capa fija)

Fecha: 24 de noviembre de 2026. Pedido de Carlos («Diagnostica primero»). Se escribe antes de correr nada.

**Estatus.** Diagnóstico, no verificación. Ya se conocen las cifras de T5 y de T2 y el código de las dos implementaciones. Sirve para decidir con qué cifras se escribe `t5/cifras_capa_fija.md`. No se citará como comprobación independiente.

## 1. Qué se sabe

- Con capa fija, la segunda lectura de OLMo-2 da en T5 (código de referencia) full 0.8633 y lean_only 0.7246. En T2 (agente) da 0.8730 y 0.7324. Δ difiere solo −0.0019. En los otros tres modelos, las 9 cifras quedan dentro de 0.005.
- Con capa fija no hay selección de capa. Lo que queda distinto entre las dos implementaciones es:
  - **el ajuste:** la referencia usa `LogisticRegression(C=1, solver="lbfgs", max_iter=5000)` con la tolerancia por defecto (1e-4), sobre activaciones float32 (`probe_referencia.lr`, línea 70). El agente resuelve el mismo problema en el espacio de filas, en float64, con newton-cholesky y tol 1e-10 (`nivel_b_segunda.ajustar`);
  - **posiblemente, las particiones:** el agente ordena las filas por id, mientras que la referencia sigue el orden del manifiesto. Las dos usan `StratifiedGroupKFold(5, shuffle=True)` por archivo, con las semillas 0 a 4.

## 2. Qué se corre

Un guion nuevo, `encargo_2026-11-23/t5b/diagnostico.py`. No modifica ningún archivo existente. Corre en CPU, con `nice` y 2 procesos.

1. **Comparación por fila, sin ajustar nada.** Se emparejan por id de candidato las filas de `t5/puntajes_olmo2_7b.npz` y de `nivel_b/segunda_implementacion_2026-11-23/puntajes_olmo2_7b_ii.npz`. Se reportan la correlación de Spearman y la diferencia absoluta máxima y mediana de los puntajes (full y lean_only). También se reporta si la asignación a los pliegues externos coincide fila por fila en las 5 semillas. Para eso se reconstruyen las dos particiones con el código de cada implementación (`probe_referencia.particiones` sobre el orden de la referencia y `nivel_b_segunda.particiones` sobre el orden del agente).
2. **Referencia con ajuste convergido.** Es el mismo procedimiento que T5 (capa fija, `correr_condicion`, `puntajes`, `boot_p`), pero con `probe_referencia.lr` sustituida en tiempo de ejecución por `LogisticRegression(C=1, solver="lbfgs", tol=1e-10, max_iter=100000)` y las activaciones en float64. Se corre en los cuatro modelos, para ver si también mueve a los otros tres. Se reportan full, lean_only y Δ con su intervalo, y cuántos ajustes emiten aviso de no convergencia.
3. **Solo si en el punto 1 las particiones no coinciden:** la referencia sin cambios (como T5), pero con las particiones del agente, en OLMo-2.

## 3. Lectura

- Si el punto 2 deja OLMo-2 dentro de 0.005 de T2 en las tres cifras, la causa es la convergencia del ajuste de la referencia. Es una decisión de implementación de la referencia, no un error de cálculo.
- Si las particiones no coinciden y el punto 3 cierra la diferencia, la causa son las particiones.
- Si nada la cierra, se reporta como diferencia sin explicar, con lo que dio cada punto.
- En todos los casos se reportan las 12 cifras del panel con el ajuste convergido, al lado de las de T5 y T2.

## 4. Lo que no decide

No decide con qué cifras se escribe `cifras_capa_fija.md`: si con las de T5 (el código de referencia, el mismo de las demás tablas del artículo) o con el ajuste convergido. Eso lo decide Carlos con este diagnóstico a la vista.
