# Enmienda a la regla T1 para Llama-3.1-8B y Gemma-3-4B (propuesta)

Fecha: 23 de noviembre de 2026. Propuesta pedida por Carlos, escrita antes de correr ninguno de los dos modelos. Qwen3-4B y OLMo-2 siguen con la regla T1 sin cambios.

## Qué cambia

Solo el número de direcciones de control, y en consecuencia el número de condiciones por fila:

- **1a.** 200 direcciones al azar, j = 0 a 199. Son las semillas 2000 a 2199, las 200 primeras de las 1000 ya construidas en `control_fuerte/<modelo>/azar.npy`, y siguen incluyendo las 20 del artículo.
- **1b.** 100 barajadas, b = 0 a 99. Son las semillas 900000 a 900099, las 100 primeras de las 200 ya construidas.
- **Condiciones por fila:** 303 (base, placebo, `desp2_dm`, 200 al azar y 100 barajadas), en vez de 1203.

## Qué no cambia

La operación, la lectura, f = 2, el h verdadero, los signos, las particiones y el lote se quedan como están. El criterio nuevo se queda igual: `np.quantile(·, 0.99)` lineal, con desigualdad estricta, ahora sobre las 200 y las 100. El criterio viejo usa la media de las 200. Se mantienen la comprobación de reproducción con las 20 originales y el estatus: no es réplica en datos nuevos.

## Lo que cuesta en precisión

- Con 200 direcciones, el cuantil 0.99 cae entre la 198.ª y la 199.ª caída ordenada. Superarlo equivale a que como mucho 2 direcciones al azar igualen o superen a la diferencia de medias.
- Con 100 barajadas, cae entre la 99.ª y la 100.ª. Superarlo equivale, en la práctica, a superar a todas menos, como mucho, una.
- El valor p empírico más pequeño posible es 1/201 con las al azar y 1/101 con las barajadas, frente a 1/1001 y 1/201 con la regla completa.
- El percentil empírico se estima con menos resolución, en pasos de 0.005 y 0.01.

## Tiempo estimado

Se calculó escalando la velocidad sostenida de Qwen3-4B en esta corrida (~0.28 s por condición) por la razón entre modelos medida en S5, en este mismo Mac: Gemma-3 tarda 1.79 veces lo de Qwen3-4B por condición y Llama-3.1, 2.15 veces. El humo de cada modelo da la cifra real.

| Modelo | Regla completa (1203 condiciones) | Enmienda (303 condiciones) |
|---|---|---|
| Llama-3.1-8B | ~154 h (6.4 días) | ~39 h (1.6 días) |
| Gemma-3-4B | ~128 h (5.3 días) | ~32 h (1.3 días) |

Con la regla completa, OLMo-2 tardaría unas 250 h (10.5 días), con su razón de 3.53 en S5. Esa razón pudo estar inflada por la memoria. Su humo, que correrá el jueves al terminar Qwen3-4B, dará la cifra real.
