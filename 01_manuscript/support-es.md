# Un umbral de un vértice en el redondeo de particiones de aristas en cliques de grafos split

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · <https://orcid.org/0009-0003-6068-4096>

Preprint 1.0 · 26 de diciembre de 2026

DOI <https://doi.org/10.5281/zenodo.25645822> · [PDF](support-es.pdf) · [LaTeX](support-es.tex)  
<https://github.com/jtraverso/split-clique-rounding>

## Resumen

En una partición fraccionaria de aristas en cliques, cada arista recibe peso total uno. Al redondear podemos conservar cliques enteras de cualquier soporte óptimo y cubrir una a una las aristas restantes. También admitimos subcliques de las cliques del soporte, siempre que tengan al menos $k$ vértices. Demostramos que aumentar $k$ en una unidad puede elevar el coste mínimo en $(1/4+o(1))n^2$. Para todo $n$ suficientemente grande construimos un grafo split conexo y un entero $R\sim\sqrt n$ para los que el coste es subcuadrático en $R$, asintótico a la mitad del número de aristas en $R+1$ y asintótico al número de aristas en $R+t$ siempre que $t\to\infty$. Tanto el mínimo sin restricciones como su diferencia con el mínimo fraccionario son asintóticos a $n$. La prueba identifica el soporte óptimo y acota el ahorro que proporcionan las transversales parciales de distintos tamaños.

**Palabras clave.** Particiones de aristas en cliques, grafos split, redondeo fraccionario, diseños de empaquetamiento.

**Clasificación MSC 2020.** Principal 05C70. Secundarias 05B40, 90C05.

## 1. La elección de las cliques

Una partición de las aristas de un grafo $G$ en cliques de orden al menos dos cubre cada arista exactamente una vez. Denotamos por $\operatorname{cp}(G)$ el menor número de piezas de una partición de este tipo. En una partición fraccionaria, la elección de cada clique $Q$ se sustituye por un peso $x_Q\ge 0$. El coste mínimo es

$$
\operatorname{cp}^*(G)=\min\left\{\sum_Q x_Q:\ \sum_{Q\supseteq e}x_Q=1\quad(e\in E(G)),\quad x_Q\ge0\right\}.
$$

Chen, Erdős y Ordman [1] estudiaron el máximo de $\operatorname{cp}(G)$ entre los grafos split de un orden dado. Otra cuestión es cuánto se ahorra al permitir pesos fraccionarios en un mismo grafo. Balogh, He, Krueger, Nguyen y Wigal [2, Teorema 1.10] demostraron un teorema de redondeo que, para costes unitarios, da $\operatorname{cp}(G)-\operatorname{cp}^*(G)=o(n^2)$ uniformemente sobre los grafos de orden $n$. En el primer artículo de la serie Split Gap [3] construimos grafos split en los que esta diferencia supera $n^{2-\varepsilon}$ para todo $\varepsilon>0$ fijo y todo $n$ suficientemente grande. Ambos resultados permiten emplear cualquier clique de $G$ en la partición entera.

Sea $\mathcal S(G)$ el conjunto de cliques que reciben peso positivo en al menos una partición fraccionaria óptima. Denotamos por $p_{\mathrm{supp}}(G)$ el tamaño mínimo de una partición entera que solo emplea elementos de $\mathcal S(G)$ y aristas individuales.

Esta definición evita que el valor dependa del óptimo elegido. En efecto, para cada elemento de $\mathcal S(G)$ podemos elegir un óptimo que lo contenga. Si el grafo tiene aristas, el promedio de estos óptimos, que son finitos en número, es óptimo y tiene soporte exactamente $\mathcal S(G)$. Así, $p_{\mathrm{supp}}$ mide lo que se puede conseguir incluso con la elección más favorable de un óptimo fraccionario.

Supongamos que dos cliques del soporte comparten una arista. Si conservamos entera la primera, no podemos hacer lo mismo con la segunda, pero al retirar un extremo de la arista quizá podamos aprovechar casi toda la segunda clique. Si la intersección es mayor, a lo sumo uno de sus vértices puede quedar en la segunda pieza. Para medir el coste de estas reparaciones, fijamos un tamaño mínimo para las piezas recortadas. La restricción se refiere a las piezas disponibles y es independiente del orden en que las elegiría un algoritmo de redondeo.

Para un entero $k\ge3$, sea $p_k(G)$ el tamaño mínimo de una partición de aristas en cliques en la que cada pieza es una arista individual, un elemento de $\mathcal S(G)$ o un subconjunto de al menos $k$ vértices de un elemento de $\mathcal S(G)$. Una misma clique del soporte puede aportar varias piezas. Las aristas individuales y las cliques enteras del soporte siguen permitidas aunque su tamaño sea menor que $k$. Al aumentar $k$, el mínimo nunca disminuye.

**Teorema 1.1.** Existen sucesiones de grafos $G_n$ y de enteros $R=R_n\sim\sqrt n$ tales que, para todo $n$ suficientemente grande, $G_n$ es un grafo split conexo de $n$ vértices. Con $m=|E(G_n)|$, tenemos $m\sim n^2/2$ y

$$
\frac{p_R(G_n)}m\longrightarrow0,\qquad
\frac{p_{R+1}(G_n)}m\longrightarrow\frac12,\qquad
\frac{p_{R+t}(G_n)}m\longrightarrow1
$$

para toda sucesión de enteros positivos $t=t_n\to\infty$. En los mismos grafos,

$$
\operatorname{cp}(G_n)\sim n,\qquad
\operatorname{cp}(G_n)-\operatorname{cp}^*(G_n)\sim n.
$$

En particular, $p_{R+1}(G_n)-p_R(G_n)=(1/4+o(1))n^2$. Como $p_k(G_n)\le p_{\mathrm{supp}}(G_n)\le m$, el último límite de los costes restringidos también da $p_{\mathrm{supp}}(G_n)\sim m$. Incluso la mejor elección de cliques enteras del soporte solo ahorra $o(m)$ piezas.

El núcleo de nuestro grafo split es una clique. Tomarlo entero da una partición de bajo coste, pero ninguna partición fraccionaria óptima lo utiliza. Las opciones restantes conducen a un problema de empaquetamiento. Dos piezas pueden compartir a lo sumo un vértice, de modo que en un núcleo de $v$ vértices la segunda cota de Johnson [4, 5] empieza a limitar el número de bloques en cuanto $k^2>v$. La cota clásica cuenta bloques de un tamaño común. Para obtener el salto en el coste de la partición, identificamos todo el soporte óptimo y acotamos el ahorro total cuando los bloques tienen tamaños distintos. Cada vértice adicional de un bloque aumenta el ahorro que aporta, pero reduce el margen para incorporar otros bloques.

## 2. El grafo y su óptimo fraccionario

Un grafo split se compone de una clique, que llamamos núcleo, y un conjunto independiente cuyos vértices llamamos anfitriones. Dividimos un núcleo de $sq$ vértices en clases $C_1,\ldots,C_s$ de tamaño $q$ y añadimos $s$ anfitriones. El vecindario del anfitrión $h_i$ es $C_i$. En el grafo resultante $G_{s,q}$ escribimos $H_i=C_i\cup\{h_i\}$ y llamamos transversal completa a un conjunto formado por un vértice del núcleo de cada clase y ningún anfitrión. Sea $B_s=\binom{s}{2}$.

**Proposición 2.1.** Para $q\ge2$ y $s\ge2q^2$, el conjunto $\mathcal S(G_{s,q})$ consta de las $s$ cliques $H_i$ y las $q^s$ transversales completas. Además,

$$
\begin{aligned}
\operatorname{cp}^*(G_{s,q})&=s+q^2,\\
\operatorname{cp}(G_{s,q})&=sq+1,\\
p_{\mathrm{supp}}(G_{s,q})&=s+q+(q^2-q)B_s.
\end{aligned}
$$

Las cliques $H_i$ cubren todas las aristas incidentes con los anfitriones y todos los pares de una misma clase. Queda el grafo completo $s$-partito con partes de tamaño $q$. Para $q=2$ es el grafo de cóctel estudiado por Gregory, McGuinness y Wallis [6]. Las transversales binarias también aparecen en el argumento de cubrimiento de [2, Proposición 5.3]. Aquí necesitamos igualdad en cada arista, incluidas las que se retiran al pasar al grafo multipartito.

Al dar peso uno a cada $H_i$ obtenemos una partición fraccionaria particularmente sencilla de las aristas restantes. Cada par de vértices de clases distintas fija dos entradas de una transversal, por lo que pertenece a $q^{s-2}$ transversales. Al asignar peso $q^{2-s}$ a cada una, el par recibe peso total uno. El coste es

$$
s+q^s q^{2-s}=s+q^2.
$$

Para determinar qué cliques pueden aparecer en algún óptimo, asignamos a cada arista $e$ un precio

$$
y_e=\begin{cases}
1/B_s &\text{si sus extremos están en clases distintas del núcleo},\\
-4/s &\text{si sus extremos están en la misma clase del núcleo},\\
1/q+2(q-1)/s &\text{si incide en un anfitrión}.
\end{cases}
$$

El precio de una arista puede ser negativo porque su carga se fija mediante una igualdad. Denotemos por $y(Q)$ la suma de los precios de las aristas de $Q$. Si $Q$ contiene a $h_i$ y a $j$ de sus vecinos, entonces

$$
\begin{aligned}
y(Q)&=j\left(\frac1q+\frac{2(q-1)}s\right)-\frac4s\binom j2
=\frac jq+\frac{2j(q-j)}s,\\
1-y(Q)&=(q-j)\left(\frac1q-\frac{2j}s\right).
\end{aligned}
$$

Como $s\ge2q^2$, para $1\le j<q$ el segundo factor es al menos $1/q-(q-1)/q^2=1/q^2$. Entre las cliques que contienen a $h_i$, solo $H_i$ tiene precio uno.

Para una clique $Q$ del núcleo sea $a_i=|Q\cap C_i|$. Podemos calcular su precio sumando las contribuciones de cada par de clases. Como cada $i$ aparece en $s-1$ pares y $4B_s/s=2(s-1)$, tenemos

$$
\begin{aligned}
B_s(1-y(Q))
&=B_s-\sum_{i<j}a_i a_j+2(s-1)\sum_i\binom{a_i}{2}\\
&=\sum_{i<j}\bigl(1-a_i a_j+a_i(a_i-1)+a_j(a_j-1)\bigr)\\
&=\frac12\sum_{i<j}\bigl((a_i-a_j)^2+(a_i-1)^2+(a_j-1)^2\bigr).
\end{aligned}
$$

La suma se anula precisamente cuando todos los $a_i=1$. Por tanto, las únicas cliques del núcleo de precio uno son las transversales completas.

Para toda partición fraccionaria $x$, las ecuaciones de las aristas dan

$$
\sum_Q x_Q y(Q)=\sum_e y_e\sum_{Q\supseteq e}x_Q=\sum_e y_e.\qquad\text{Luego}\qquad
\sum_Q x_Q-\sum_e y_e=\sum_Q x_Q(1-y(Q))\ge0.
$$

La partición construida al comienzo de la sección alcanza la igualdad, de modo que la suma de los precios de las aristas es $s+q^2$. Todo óptimo debe alcanzar también la igualdad. Cada sumando de la derecha es no negativo, de modo que un peso positivo obliga a que $y(Q)=1$. Recíprocamente, nuestra construcción asigna peso positivo a toda clique de precio uno. Quedan probadas la fórmula del óptimo fraccionario y la descripción de $\mathcal S(G_{s,q})$.

## 3. Dos particiones enteras

**El mínimo sin restricciones.** Si tomamos el núcleo como una sola clique, quedan $sq$ aristas incidentes con los anfitriones. Para probar que hacen falta $sq+1$ piezas empleamos un argumento de incidencias relacionado con el teorema de de Bruijn y Erdős sobre particiones de pares [7]. Conservar la fila de un anfitrión en la matriz de incidencia aporta la unidad adicional que necesitamos.

Fijemos una partición entera cualquiera con $b$ piezas. Para cada vértice $u$ sea $r_u\in\mathbb R^b$ su vector de incidencia en las piezas. Dos filas distintas tienen producto interno uno si sus vértices son adyacentes y cero en caso contrario. Para un vértice del núcleo $u\in C_i$, la arista $uh_i$ y una arista de $u$ a otra clase no pueden pertenecer a la misma pieza. Por tanto, $d_u=\langle r_u,r_u\rangle\ge2$.

Consideremos una relación lineal entre las filas del núcleo y la fila de $h_1$,

$$
t r_{h_1}+\sum_{u\text{ en el núcleo}}\alpha_u r_u=0,
\qquad S=\sum_{u\text{ en el núcleo}}\alpha_u.
$$

Al tomar el producto interno con $r_u$ obtenemos

$$
(d_u-1)\alpha_u+S+t\,\mathbf 1_{\{u\in C_1\}}=0. \tag{1}
$$

El producto interno con $r_{h_2}$ da $\sum_{u\in C_2}\alpha_u=0$. En $C_2$, la ecuación (1) implica $\alpha_u=-S/(d_u-1)$. Al sumar sobre esa clase obtenemos

$$
0=-S\sum_{u\in C_2}\frac1{d_u-1}.
$$

La suma es positiva, así que $S=0$. La ecuación (1) da ahora $\alpha_u=0$ fuera de $C_1$. Por tanto, los coeficientes de $C_1$ también suman cero. En esa clase valen $-t/(d_u-1)$, y el mismo argumento da $t=0$. Todos los coeficientes se anulan, por lo que $b\ge sq+1$.

**El mínimo con el soporte óptimo.** Las $H_i$ no comparten aristas entre sí ni con ninguna transversal. Podemos incluirlas todas en una partición restringida mínima. Omitir $H_i$ obligaría a cubrir cada una de sus aristas por separado.

Etiquetamos los vértices de cada clase con los mismos $q$ símbolos. Una transversal completa es una palabra de longitud $s$. Dos palabras comparten una arista exactamente cuando coinciden en al menos dos posiciones. Las palabras elegidas forman, por tanto, un código de distancia mínima al menos $s-1$. Usamos el recuento de pares en que se basa la cota de Plotkin [8].

Supongamos que pudiéramos elegir $q+1$ palabras. En cada posición, al menos dos palabras usan el mismo símbolo. Asignamos esa posición a uno de esos pares. Ningún par puede recibir dos posiciones. Se sigue que

$$
s\le\binom{q+1}{2}<2q^2,
$$

en contradicción con la hipótesis. Las $q$ palabras constantes alcanzan la cota. Cada una cubre $B_s$ aristas y sustituye esas $B_s$ aristas por una sola pieza. De las $q^2B_s$ aristas entre clases, quedan precisamente $(q^2-q)B_s$ tras elegir estas $q$ transversales. Al incluir las cliques con anfitrión obtenemos

$$
p_{\mathrm{supp}}(G_{s,q})=s+q+(q^2-q)B_s.
$$

Esto demuestra la Proposición 2.1.

## 4. El ahorro con bloques de distintos tamaños

Una transversal parcial contiene a lo sumo un vértice de cada clase. Se extiende a una transversal completa eligiendo un vértice en cada clase que no esté representada. Por la Proposición 2.1, podemos emplear toda transversal parcial de tamaño al menos $k$ para $3\le k\le s$. Podemos seguir tomando todas las $H_i$. En efecto, toda pieza admisible que use una arista de $H_i$ está contenida en $H_i$, de modo que podemos reemplazar todas esas piezas por $H_i$.

Escribamos $v=sq$, $W(l)=\binom l2-1$ y $M=s+q^2 B_s$. Tomar las $H_i$ y cubrir cada arista restante por separado cuesta $M$. Una transversal parcial de tamaño $l$ sustituye $\binom l2$ aristas por una sola pieza. Por tanto,

$$
p_k(G_{s,q})=M-\max_{\mathcal B}\sum_{B\in\mathcal B}W(|B|),\tag{2}
$$

donde los bloques de $\mathcal B$ son transversales parciales de tamaños entre $k$ y $s$ y dos bloques distintos se cortan en a lo sumo un vértice. Esta condición equivale a que no compartan aristas. Toda familia de este tipo se extiende a una partición añadiendo las $H_i$ y las aristas individuales que quedan sin cubrir.

Cuando todos los bloques tienen el mismo tamaño, el recuento de incidencias que sustenta la segunda cota de Johnson controla el número de bloques [4, 5]. Aquí un bloque más largo proporciona un ahorro mayor. Llevaremos la cuenta de los vértices que exceden el tamaño mínimo, con multiplicidad.

**Lema 4.1.** Supongamos que $b$ subconjuntos de un conjunto de $v$ elementos tienen tamaños entre $k$ y $s$, con $3\le k\le s$, y que dos cualesquiera se cortan en a lo sumo un punto. Si $X=\sum_B(|B|-k)$, entonces

$$
(k^2-v)b+kX\le v(k-1),\qquad
\sum_B W(|B|)\le bW(k)+\frac{s+k-1}{2}X.\tag{3}
$$

**Demostración.** Sea $d_x$ el número de bloques que contienen a $x$, de modo que $D=\sum_x d_x=bk+X$. Cada par ordenado de bloques distintos contribuye a lo sumo una unidad a $\sum_x d_x(d_x-1)$. Por Cauchy–Schwarz,

$$
D^2\le v\sum_x d_x^2
=v\left(D+\sum_x d_x(d_x-1)\right)
\le v\bigl(D+b(b-1)\bigr).
$$

Si $b>0$, al dividir por $D$ y usar la cota $D\ge bk$ obtenemos $D\le v+v(b-1)/k$. Al sustituir $D=bk+X$ resulta la primera desigualdad, que también vale para $b=0$. Para la segunda sumamos la identidad $W(l)-W(k)=(l-k)(l+k-1)/2$ y usamos $l\le s$. $\square$

El caso $v=R^2-1$ explica el umbral. Para $k=R+1$ tenemos $k^2-v=2k$, y (3) se reduce a $2b+X\le R(R-1)$. Si escribimos $b_*=\binom R2$, obtenemos

$$
b_*W(R+1)-\sum_B W(|B|)
\ \ge\ (b_*-b)\bigl(W(R+1)-s-R\bigr).\tag{4}
$$

Así, cuando $W(R+1)>s+R$, alcanzar $b_*W(R+1)$ exige exactamente $b_*$ bloques, todos de tamaño $R+1$. En efecto, al sustituir $b=b_*$ resulta $X=0$. La igualdad en Cauchy–Schwarz obliga a que cada punto tenga grado $D/v=R/2$, y la igualdad en el recuento de pares ordenados obliga a que cada par de bloques se corte en exactamente un punto.

## 5. Dos empaquetamientos sobre el mismo núcleo

Sea $P\ge4$ una potencia de primo. Tomamos

$$
R=P^2,\qquad q=P-1,\qquad s=(P^2+1)(P+1).
$$

Entonces $s\ge2q^2$, $v=sq=R^2-1$ y $s\le(R^2-1)/3$. En particular, $W(R+1)>s+R$. Indexamos $R+1$ columnas por $\mathbb F_R\cup\{\infty\}$. Cada columna contiene un punto por cada elemento no nulo del cuerpo. Como $R-1=(P-1)(P+1)$, cada columna se divide en $P+1$ clases de tamaño $q$. Una palabra que elige a lo sumo un punto de cada columna da automáticamente una transversal parcial.

**Bloques de tamaño $R$.** Para cada $(a,b)\ne(0,0)$ de $\mathbb F_R^2$, la entrada en $t\in\mathbb F_R$ es $at+b$ y la entrada en el infinito es $a$. Omitimos el único cero. Si $a=0$, este cero aparece en el infinito. En caso contrario aparece en $-b/a$.

La diferencia de dos palabras distintas antes de la omisión tiene exactamente un cero. Tras la omisión coinciden en a lo sumo una columna. Recíprocamente, fijar dos entradas no nulas en columnas distintas determina ambos coeficientes de manera única. Por tanto, los $R^2-1$ bloques cubren exactamente una vez cada par de puntos situados en columnas distintas. Dentro de una columna solo los pares de clases distintas requieren todavía aristas individuales. Resulta

$$
\begin{aligned}
p_R(G_{s,q})
&\le M-(R^2-1)W(R)\\
&=s+R^2-1+(R+1)\left(\binom{R-1}{2}-\frac{(R-1)(q-1)}2\right)
=O(R^3).
\end{aligned}\tag{5}
$$

**Bloques de tamaño $R+1$.** Usamos ahora los valores de $t^2+at+b$ para $t$ finito y conservamos $a$ en el infinito. Necesitamos $a\ne0$ y un polinomio sin raíces en $\mathbb F_R$. Los términos cuadráticos se cancelan al restar dos palabras, de modo que dos palabras distintas siguen coincidiendo en exactamente una columna.

Para $a\ne0$ fijo, los valores prohibidos de $b$ forman la imagen de $t\mapsto -t^2-at$. Dos argumentos dan el mismo valor precisamente cuando son iguales o suman $-a$. La involución $t\mapsto-a-t$ tiene a lo sumo un punto fijo, pues todo punto fijo satisface $2t=-a$ y $a\ne0$. Quedan así al menos $(R-1)/2$ opciones para $b$ por cada una de las $R-1$ opciones para $a$. En característica dos la involución no tiene puntos fijos y quedan exactamente $R/2$ opciones para $b$.

**Proposición 5.1.** Para los parámetros anteriores,

$$
M-\binom R2 W(R+1)\le p_{R+1}(G_{s,q})
\le M-\frac{(R-1)^2}{2}W(R+1).\tag{6}
$$

Cuando $P$ es una potencia de dos, se alcanza la igualdad a la izquierda.

En efecto, (4) da la cota inferior para cualquier combinación de tamaños y las palabras cuadráticas dan la superior. En característica dos producen exactamente $\binom R2$ bloques y alcanzan la cota de (4). En este caso toda familia de bloques transversales que minimiza el coste tiene las propiedades de incidencia que siguen a (4). En la estructura de incidencia dual, las palabras pasan a ser puntos y cada vértice del núcleo da un bloque de $R/2$ palabras. Cada par de palabras pertenece a exactamente uno de esos bloques. Son los parámetros del diseño de Steiner asociado al dual de un hiperóvalo [9].

| $R$ | Vértices | Aristas | Cota superior de $p_R$ | $p_{R+1}$ exacto |
|---:|---:|---:|---:|---:|
| 16 | 340 | 32,640 | 1,870 | 16,015 |
| 64 | 4,680 | 8,386,560 | 119,340 | 4,179,501 |

*Tabla 1. Costes en un mismo grafo sin hojas añadidas antes y después de aumentar en uno el tamaño mínimo de las subcliques. La cuarta columna usa (5) y la quinta, la igualdad en (6).*

## 6. Demostración del Teorema 1.1

Para $n$ suficientemente grande, sea $u=\lfloor n^{1/4}\rfloor$ y sea $P$ la mayor potencia de primo estrictamente menor que $u$. Entonces $P\sim u$. En efecto, si $\psi(x)=\sum_{j\le x}\Lambda(j)$ es la función sumatoria de von Mangoldt, la elección de $P$ da $\psi(P)=\psi(u-1)$. Las potencias de dos bastan para asegurar que $P$ tiende a infinito. Ambos argumentos tienden, por tanto, a infinito, y el teorema de los números primos $\psi(x)\sim x$ da la equivalencia. En particular, $n\sim P^4=R^2$.

El número de vértices del grafo de la Sección 5 satisface

$$
v+s=P^4+P^3+P^2+P\le(P+1)^4\le n.
$$

Añadimos $r=n-v-s=o(n)$ hojas a un mismo vértice del núcleo. El grafo resultante $G_n$ es conexo y split. Cada nueva arista pertenece únicamente a su propia clique de dos vértices. Por tanto, al restringir cualquier partición entera o fraccionaria al grafo original, el coste disminuye exactamente en $r$. Recíprocamente, toda partición se extiende mediante las $r$ aristas forzadas. El soporte óptimo solo incorpora estas aristas, de modo que la misma identidad de costes vale para cada $p_k$.

Ahora $v=R^2-1$, $s=O(P^3)$ y $q=P-1$. En particular, $R=\lceil\sqrt v\rceil$. Tenemos

$$
m=\binom v2+v+r\sim R^4/2,\qquad
M=s+q^2\binom s2\sim R^4/2.
$$

La Proposición 2.1 da $\operatorname{cp}(G_n)=P^4+r\sim n$ y $\operatorname{cp}^*(G_n)=s+q^2+r=o(n)$. Como $r=o(n)$, de (5) se sigue que $p_R(G_n)=o(m)$. En (6) ambos ahorros son asintóticos a $R^4/4$, por lo que $p_{R+1}(G_n)\sim m/2$.

Para el límite restante, sean $t=t_n\to\infty$, $d=\min(t,P)$ y $k=R+d$. Por monotonía, $p_{R+t}\ge p_k$ y tenemos $k\le s$. Para cualquier familia de (2), la primera desigualdad de (3) y $k^2-v\ge dk$ dan $db+X\le v$. Como $W(k)\le k^2$ y $(s+k-1)/2\le s$, obtenemos

$$
\sum_B W(|B|)
\le b k^2+s X
\le v\left(\frac{R^2}{d}+2R+d+s\right)
\le R^2\left(\frac{R^2}{d}+4s\right).
$$

Esta expresión es $o(R^4)$ porque $d\to\infty$ y $s=o(R^2)$. En consecuencia, $p_{R+t}(G_n)\ge M+r-o(R^4)\sim m$. Las aristas individuales dan la cota superior correspondiente y completan la demostración.

La posición del umbral depende del tamaño del núcleo. En efecto, $n\ge(P+1)^4$ implica $\lfloor\sqrt n\rfloor-R\ge 2P+1\to\infty$. Por tanto, al sustituir $R$ por $\lfloor\sqrt n\rfloor$ el coste ya está en el último régimen del Teorema 1.1.

**Corolario 6.1.** Para cada entero fijo $t\ge1$ los mismos grafos satisfacen

$$
\liminf_{n\to\infty}\frac{p_{R+t}(G_n)}{m}\ge 1-\frac{1}{2t}.
$$

Para $t=1$ la cota es exacta por el Teorema 1.1. Para $t\ge2$ fijo desconocemos si el cociente converge o si la cota es exacta en esta familia.

**Demostración.** Para $n$ grande se cumple $t\le P$, de modo que $k=R+t\le s$. Como $k^2-v=2Rt+t^2+1$, la desigualdad (3) da $2Rt b+kX\le R^2 k$. Luego $b\le Rk/(2t)$ y $X\le R^2$. Al usar $W(k)\le k^2/2$ en la segunda parte de (3) obtenemos

$$
\sum_B W(|B|)\le \frac{R(R+t)^3}{4t}+sR^2
\le \frac{R^4}{4t}+3sR^2.
$$

En el último paso usamos $(1+x)^3\le 1+7x$ para $x=t/R\in[0,1]$ y $R\le s$. Restamos este ahorro de $M+r$, dividimos por $m\sim R^4/2$ y usamos $s=o(R^2)$ para concluir. $\square$

También queda abierto el mínimo exacto en $R$.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

Se utilizó ChatGPT/Codex, de OpenAI, para explorar y comprobar argumentos y preparar el manuscrito. Claude, de Anthropic, y Gemini, de Google, se utilizaron para revisar los argumentos y el manuscrito.

Se utilizó Certo [10] para comprobar identidades y desigualdades polinómicas y Python para verificar los ejemplos finitos de la Tabla 1. Estos cálculos orientaron el desarrollo de los argumentos. Las comprobaciones finitas no se consideraron demostraciones de enunciados universales.

El autor asume la responsabilidad de los argumentos, las citas, el código y la presentación. Ningún sistema de IA figura como autor.

## Referencias

[1] G.-T. Chen, P. Erdős, and E. T. Ordman, Clique partitions of split graphs, in *Combinatorics, Graph Theory, Algorithms, and Applications* (Beijing, 1993), World Scientific, Singapore, 1994, 21–30. <https://ordman.net/MathResearch/CEOClique_Parts.pdf>

[2] J. Balogh, J. He, R. A. Krueger, T. Nguyen, and M. C. Wigal, Clique covers and decompositions of cliques of graphs, *Advances in Combinatorics* (2026), Paper No. 9. <https://doi.org/10.19086/aic.2026.9>

[3] J. P. Traverso Gianini, *Nearly quadratic additive gaps for edge-clique partitions of split graphs*, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24408988>

[4] D. R. Stinson, An explicit formulation of the second Johnson bound, *Bulletin of the ICA* **8** (1993), 86–92. <https://cs.uwaterloo.ca/~dstinson/papers/J127.pdf>

[5] A. C. Burgess, P. Danziger, D. Horsley, and M. T. Javed, *Packing designs with large block size*, arXiv:2410.22607v2 (2025). <https://arxiv.org/abs/2410.22607v2>

[6] D. A. Gregory, S. McGuinness, and W. D. Wallis, Clique partitions of the cocktail party graph, *Discrete Mathematics* **59** (1986), 267–273. <https://doi.org/10.1016/0012-365X(86)90173-1>

[7] N. G. de Bruijn and P. Erdős, On a combinatorial problem, *Indagationes Mathematicae* **10** (1948), 421–423. <https://www.renyi.hu/~p_erdos/1948-01.pdf>

[8] C. Mackenzie and J. Seberry, Maximal q-ary codes and Plotkin’s bound, *Ars Combinatoria* **26B** (1988), 37–50. <https://documents.uow.edu.au/~jennie/WEBPDF/120_1988.pdf>

[9] V. D. Tonchev, *On resolvable Steiner 2-designs and maximal arcs in projective planes*, arXiv:1606.00697 (2016). <https://arxiv.org/abs/1606.00697>

[10] *Certo Math*, version 0.40.0, Python package. <https://pypi.org/project/certo-math/0.40.0/>

[11] A. Kontorovich and T. Tao (organizers), *Prime Number Theorem and More*, PNT+ collaborative Lean formalization, revision 127b50e. <https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea>

## Apéndice A. Formalización en Lean

### A.1. Lectura del resultado

La declaración principal `Transition.transition` elige un grafo `witnessGraph n` y un umbral `R n` por orden. El orden prescrito, la propiedad de ser split y la conexidad se cumplen para todo $n$ suficientemente grande. El límite $R^2/n\to1$ implica $R\sim\sqrt n$ porque el umbral es no negativo. El número de aristas, ambos costes ordinarios y todos los costes restringidos corresponden al mismo grafo.

El predicado `Transition.allow` admite una arista individual, una clique entera del soporte o un subconjunto de una clique del soporte con al menos $k$ vértices. La pertenencia al soporte exige peso estrictamente positivo en una partición factible que alcanza el mínimo fraccionario. Solo la tercera opción está sujeta al umbral de tamaño. El predicado `Transition.legal` exige además una partición entera exacta. El mínimo `Transition.price` se toma sobre costes naturales. Siempre existe una partición en aristas individuales.

Los tres límites de costes restringidos tienen denominador $m$. El último vale para toda sucesión $t_n\to\infty$ una vez fijados los grafos. La declaración `Transition.jump` cambia el denominador a $n^2$ y demuestra

$$
\lim_{n\to\infty}\frac{p_{R+1}(G_n)-p_R(G_n)}{n^2}=\frac14.
$$

La brecha ordinaria dividida por $n$ tiende a uno. Los archivos `06_proof_ledger/ledger-en.md` y `06_proof_ledger/ledger-es.md` identifican las declaraciones para las estimaciones finitas y el paso a todo orden suficientemente grande. La interpretación mediante hiperóvalos y las comparaciones bibliográficas son explicativas.

La declaración `Transition.fixedFinite` acota el ahorro para $1\le t\le P$. Para el Corolario 6.1, `Transition.fixedOffset` prueba que todo real $y<1-1/(2t)$ queda por debajo del cociente a partir de cierto índice. Las declaraciones `Transition.floorRoot` y `Transition.supportLimit` prueban los límites en $\lfloor\sqrt n\rfloor$ y para cliques enteras del soporte con aristas individuales, respectivamente.

Las declaraciones de rigidez `SplitSupport.rigidSizes` y `SplitSupport.rigidIncidence` tratan familias abstractas de bloques. El artículo las aplica a los bloques extraídos. El promedio de soluciones óptimas y la interpretación del diseño dual se justifican en el texto. La Tabla 1 se comprueba por separado en Python.

### A.2. Convenciones de la prueba

El argumento dual multiplica los precios por $s(s-1)$. Las funciones `rep` y `cross` cuentan pares ordenados dentro de cada clase y entre clases. La función `legs` cuenta una vez cada incidencia con un anfitrión. El peso de una palabra completa es $q^2/q^s$. En la prueba de rango, las comparaciones de signos sustituyen las dos divisiones por términos diagonales positivos de la Sección 3.

El código elige en cada posición un par ordenado de palabras que coinciden. Así se obtiene $s\le q(q+1)$, que ya contradice $s\ge2q^2$ para $q\ge2$. El texto usa pares no ordenados. Ambas pruebas dan el mismo máximo de $q$ transversales completas.

### A.3. Versión congelada de las fuentes

El directorio `05_formalization` del repositorio contiene `split-clique-rounding-lean-v1.0.zip`. Cada PDF del artículo lleva una copia adjunta. El archivo reúne 35 ficheros Lean, los archivos de configuración del compilador y de Lake y el manifiesto de dependencias. Incluye además el programa de reproducción, dos licencias y una nota de procedencia. La huella SHA-256 del ZIP es

`9bbb3c85653be5c8d015eb09e75902aa2c40b98a9049d15328c46bca53c28040`.

La versión congelada usa Lean 4.35.0, revisión del compilador `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, y Mathlib en `56a005855ea17e0b0958f73ec801ae140b0a1679`. Se excluyen las dependencias externas compiladas. El archivo `FREEZE.json` enumera las huellas de las fuentes, los módulos importados, las versiones de las dependencias locales y las evidencias de compilación.

Lake compila por defecto tres objetivos. El punto de entrada matemático `Transition` importa `Transition.Identity`, `Transition.Rigidity`, `Transition.Physical` y `Transition.Profile`. Tanto `Audit` como `Consequences` importan `Transition`. El primero imprime enunciados, definiciones y dependencias axiomáticas. El segundo demuestra los cuatro resultados adicionales de A.1 e informa de sus axiomas.

### A.4. Reproducción y procedencia

Con Elan y Git instalados, se ejecutan las siguientes órdenes en la raíz del archivo descomprimido o en `05_formalization/lean`. El archivo `lake-manifest.json` fija las revisiones de Mathlib y sus dependencias.

`lake exe cache get`

`lake build`

De los 35 archivos Lean, 34 forman la base que verifica `Audit.lean`. El archivo restante, `Consequences.lean`, añade cuatro consultas a las 147 originales. En los informes de `02_validation/v1.0` solo aparecen `propext`, `Classical.choice` y `Quot.sound` en el conjunto de las 151 consultas. El programa opcional `replay.py` admite un directorio de dependencias ya compiladas.

Las definiciones de grafos y los lemas de recuento proceden de Split Gap I, registro Palomar `PALOMAR-2026-11-22-000012`, versión 1. La prueba de `WeakPNT` procede de seis módulos adaptados del proyecto colectivo PNT+, referencia [11] del artículo. Las notas de procedencia documentan ambas revisiones y las adaptaciones. No se utiliza ninguna estimación sin demostrar sobre la distribución de los primos.
