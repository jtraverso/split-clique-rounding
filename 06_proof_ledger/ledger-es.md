# Registro de pruebas de Un umbral de un vértice en el redondeo de particiones de aristas en cliques de grafos split

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · <https://orcid.org/0009-0003-6068-4096>

Preprint 1.0 · 26 de diciembre de 2026

DOI <https://doi.org/10.5281/zenodo.25645822> · [PDF](ledger-es.pdf) · [LaTeX](ledger-es.tex)  
<https://github.com/jtraverso/split-clique-rounding>

## 1. El grafo finito

**Proposición 2.1.** Bajo las hipótesis $q\ge2$ y $s\ge2q^2$, la construcción fraccionaria alcanza la cota dual. Los casos de igualdad identifican todas las columnas posibles de un soporte óptimo. Conservar una fila de anfitrión en el argumento de rango da el mínimo entero sin restricciones. Contar los pares de palabras que coinciden acota el número de transversales completas que pueden coexistir.

`Note.fractional` · `Note.support_iff` · `Note.integral` · `Note.restrictedValue`

**Identidad (2).** Para $3\le k\le s$, completar una familia factible da una cota superior del coste. Recíprocamente, el ahorro de una partición admisible no puede superar el máximo sobre los bloques extraídos. Lean expresa la realización del óptimo mediante el elemento máximo del conjunto de ahorros factibles.

`Transition.feasible` · `Transition.extract` · `Transition.packingIdentity`

## 2. El orden crítico

**Lema 4.1 y (4).** La estimación de incidencias contabiliza el exceso de longitud de cada bloque. Cuando $v=R^2-1$ y $k=R+1$, la restricción se reduce a $2b+X\le R(R-1)$. Bajo la condición $W(R+1)>s+R$, alcanzar la cota superior del ahorro obliga a que cada tamaño sea $R+1$, cada grado sea $R/2$ y cada par de bloques distintos se corte en un punto.

`SplitSupport.incidence` · `SplitSupport.mixedSavings` · `SplitSupport.critical` · `SplitSupport.rigidSizes` · `SplitSupport.rigidIncidence`

**Proposición 5.1.** Para una potencia de primo $P\ge4$ usamos $R=P^2$. Las palabras lineales realizan el coste de la construcción de (5), una cota superior del mínimo. Los polinomios cuadráticos sin raíces dan la cota superior de (6). La estimación de incidencias da la inferior aun cuando varían los tamaños. En característica dos las dos construcciones necesarias para la comparación tienen $R^2-1$ y $\binom R2$ bloques, respectivamente. Solo se certifica la optimalidad de la segunda para su objetivo.

`Transition.linearSize` · `Transition.quadSize` · `Transition.badCount` · `Transition.goodCount` · `Transition.recover` · `Transition.design` · `Transition.attainable` · `Transition.lower` · `Transition.exactEven`

## 3. De las potencias de primo a todo orden grande

**Elección de parámetros.** La mayor potencia de primo estrictamente menor que $u=\lfloor n^{1/4}\rfloor$ da el mismo valor de la función sumatoria de von Mangoldt en $P$ y $u-1$. El teorema débil de los números primos da $P^4/n\to1$. La prueba formal usa límites superiores estrictos en las sumas.

`WeakPNT` · `Transition.parSpec` · `Transition.equalSum` · `Transition.rootRatio` · `Transition.scale`

**Orden exacto.** Cada hoja añadida fuerza una arista en toda partición. Al retirar esas aristas se conserva la optimalidad sobre el grafo inicial y no cambia la condición de pertenencia al soporte para las cliques originales. Los costes ordinarios y los restringidos reciben así la misma corrección aditiva.

`Note.Pad.padCP` · `Note.Pad.padFrac` · `Note.Pad.oldOpt` · `Transition.pricePad` · `Transition.graphData` · `Transition.data`

**Teorema 1.1.** Las dos construcciones y la cota inferior crítica dan los dos primeros límites. Si $t$ tiende a infinito, la monotonía permite usar el incremento menor $\min(t,P)$ antes de aplicar la cota de incidencias. Al normalizar por el número de aristas se obtiene el tercer límite. La diferencia entre los dos primeros límites, junto con $m/n^2\to1/2$, da el salto.

`Transition.lowCost` · `Transition.midCost` · `Transition.highCost` · `Transition.normPrice` · `Transition.cpLimit` · `Transition.gapLimit` · `Transition.transition` · `Transition.jump`

**Corolario 6.1 y los otros dos umbrales.** La estimación finita acota el ahorro respecto de $M$. La asintótica divide por el número efectivo de aristas tras añadir las hojas. Tanto al tomar la raíz cuadrada entera del orden como al prohibir los bloques parciales, el cociente tiende a uno.

`Transition.fixedFinite` · `Transition.fixedOffset` · `Transition.floorRoot` · `Transition.supportLimit`

**Alcance.** La tabla se verifica por separado para $R=16,64$. Los cálculos adicionales para $R=25,49$ comprueban las cotas en característica impar. El perfil límite para $t\ge2$ fijo y el mínimo exacto en $R$ quedan abiertos en este análisis.
