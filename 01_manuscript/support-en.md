# A One-Vertex Threshold for Rounding Clique Partitions of Split Graphs

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · <https://orcid.org/0009-0003-6068-4096>

Preprint 1.0 · December 26, 2026

DOI <https://doi.org/10.5281/zenodo.25645822> · [PDF](support-en.pdf) · [LaTeX](support-en.tex)  
<https://github.com/jtraverso/split-clique-rounding>

## Abstract

A fractional edge-clique partition gives every edge total weight one. To round it, we may keep whole cliques from any optimal support and cover the remaining edges individually. We also allow subcliques of supported cliques, provided they have at least $k$ vertices. We show that increasing $k$ by one can raise the minimum cost by $(1/4+o(1))n^2$. For every sufficiently large $n$ we construct a connected split graph and an integer $R\sim\sqrt n$ for which the cost is subquadratic at $R$, asymptotic to half the number of edges at $R+1$, and asymptotic to the number of edges at $R+t$ whenever $t\to\infty$. The unrestricted minimum and its gap from the fractional minimum are both asymptotic to $n$. The proof identifies the optimal support and bounds the savings from partial transversals of different sizes.

**Keywords.** Edge-clique partitions, split graphs, fractional rounding, packing designs.

**2020 Mathematics Subject Classification.** Primary 05C70. Secondary 05B40, 90C05.

## 1. The choice of cliques

An edge-clique partition of a graph $G$ covers each edge exactly once by cliques of order at least two. We write $\operatorname{cp}(G)$ for its minimum size. A fractional partition replaces the choice of each clique $Q$ by a weight $x_Q\ge 0$. Its minimum cost is

$$
\operatorname{cp}^*(G)=\min\left\{\sum_Q x_Q:\ \sum_{Q\supseteq e}x_Q=1\quad(e\in E(G)),\quad x_Q\ge0\right\}.
$$

Chen, Erdős, and Ordman [1] studied the maximum of $\operatorname{cp}(G)$ over split graphs of a given order. A different question is how much fractional weights save on the same graph. Balogh, He, Krueger, Nguyen, and Wigal [2, Theorem 1.10] proved a rounding theorem that, for unit costs, gives $\operatorname{cp}(G)-\operatorname{cp}^*(G)=o(n^2)$ uniformly over graphs of order $n$. In the first paper of the Split Gap series [3] we constructed split graphs for which this difference exceeds $n^{2-\varepsilon}$ for every fixed $\varepsilon>0$ and all sufficiently large $n$. Both results allow the integral partition to use any clique of $G$.

Let $\mathcal S(G)$ consist of the cliques that receive positive weight in at least one optimal fractional partition. We write $p_{\mathrm{supp}}(G)$ for the minimum size of an integral partition using only members of $\mathcal S(G)$ and single edges.

This definition removes any dependence on a particular choice of optimum. In fact, for each member of $\mathcal S(G)$ we can choose an optimum containing it. On a graph with edges, the average of these finitely many optima is optimal and has support exactly $\mathcal S(G)$. Thus $p_{\mathrm{supp}}$ measures what is possible even with the most favorable choice of a fractional optimum.

Suppose two supported cliques share an edge. Keeping one clique intact rules out the other, but deleting an endpoint of the shared edge may let us keep most of the second clique. If their intersection is larger, we can retain at most one of its vertices in the second piece. We measure the cost of such repairs by prescribing how large a trimmed piece must be. The restriction is on the pieces available to a partition and is independent of the order in which a rounding algorithm might choose them.

For an integer $k\ge3$, let $p_k(G)$ be the minimum size of an edge-clique partition in which each piece is a single edge, a member of $\mathcal S(G)$, or a subset of at least $k$ vertices of a member of $\mathcal S(G)$. A supported clique may supply several pieces. Single edges and whole supported cliques remain legal even when their order is below $k$. Raising $k$ can only increase the minimum.

**Theorem 1.1.** There are sequences of graphs $G_n$ and integers $R=R_n\sim\sqrt n$ such that, for all sufficiently large $n$, $G_n$ is a connected split graph on $n$ vertices. With $m=|E(G_n)|$, we have $m\sim n^2/2$ and

$$
\frac{p_R(G_n)}m\longrightarrow0,\qquad
\frac{p_{R+1}(G_n)}m\longrightarrow\frac12,\qquad
\frac{p_{R+t}(G_n)}m\longrightarrow1
$$

for every sequence of positive integers $t=t_n\to\infty$. On the same graphs,

$$
\operatorname{cp}(G_n)\sim n,\qquad
\operatorname{cp}(G_n)-\operatorname{cp}^*(G_n)\sim n.
$$

In particular, $p_{R+1}(G_n)-p_R(G_n)=(1/4+o(1))n^2$. Since $p_k(G_n)\le p_{\mathrm{supp}}(G_n)\le m$, the last limit also gives $p_{\mathrm{supp}}(G_n)\sim m$. Even the best choice of whole supported cliques saves only $o(m)$ pieces.

The core of our split graph is a clique. Taking it whole makes the unrestricted partition inexpensive, yet no optimal fractional partition uses it. The remaining choices lead to a packing problem. Two pieces may share at most one vertex, so on $v$ core vertices the second Johnson bound [4, 5] begins to constrain the number of blocks as soon as $k^2>v$. The classical bound counts blocks of a common size. To obtain the jump in the partition cost, we identify the entire optimal support and bound the total saving when the blocks have different sizes. The extra vertices in a longer block increase its saving but reduce the number of other blocks that can fit.

## 2. The graph and its fractional optimum

A split graph consists of a clique, called the core, and an independent set whose vertices we call hosts. We partition a core of $sq$ vertices into classes $C_1,\ldots,C_s$ of size $q$ and add $s$ hosts. Host $h_i$ has neighborhood $C_i$. In the resulting graph $G_{s,q}$, write $H_i=C_i\cup\{h_i\}$ and call a set containing one core vertex from each class and no host a full transversal. Put $B_s=\binom{s}{2}$.

**Proposition 2.1.** For $q\ge2$ and $s\ge2q^2$, the set $\mathcal S(G_{s,q})$ consists of the $s$ cliques $H_i$ and all $q^s$ full transversals. Moreover,

$$
\begin{aligned}
\operatorname{cp}^*(G_{s,q})&=s+q^2,\\
\operatorname{cp}(G_{s,q})&=sq+1,\\
p_{\mathrm{supp}}(G_{s,q})&=s+q+(q^2-q)B_s.
\end{aligned}
$$

The cliques $H_i$ cover every edge incident with a host and every pair in the same class. What remains is the complete $s$-partite graph with parts of size $q$. For $q=2$ this is the cocktail party graph studied by Gregory, McGuinness, and Wallis [6]. The binary transversals also appear in the covering argument of [2, Proposition 5.3]. Here we need equality on each edge, including the edges removed in passing to the multipartite graph.

Giving each $H_i$ weight one leaves a particularly simple fractional partition of the remaining edges. Every pair in different classes fixes two entries of a transversal, so it lies in $q^{s-2}$ transversals. Weight $q^{2-s}$ on each of them gives the pair total weight one. The cost is

$$
s+q^s q^{2-s}=s+q^2.
$$

To determine which cliques can occur in any optimum, we assign each edge $e$ a price

$$
y_e=\begin{cases}
1/B_s &\text{if its endpoints lie in different core classes},\\
-4/s &\text{if its endpoints lie in the same core class},\\
1/q+2(q-1)/s &\text{if it meets a host}.
\end{cases}
$$

An edge may have negative price because its load is prescribed exactly. Write $y(Q)$ for the sum of the prices on the edges of $Q$. If $Q$ contains $h_i$ and $j$ of its neighbors, then

$$
\begin{aligned}
y(Q)&=j\left(\frac1q+\frac{2(q-1)}s\right)-\frac4s\binom j2
=\frac jq+\frac{2j(q-j)}s,\\
1-y(Q)&=(q-j)\left(\frac1q-\frac{2j}s\right).
\end{aligned}
$$

Since $s\ge2q^2$, for $1\le j<q$ the second factor is at least $1/q-(q-1)/q^2=1/q^2$. Among the cliques containing $h_i$, only $H_i$ has price one.

For a clique $Q$ in the core let $a_i=|Q\cap C_i|$. We can account for its price one pair of classes at a time. Since each $i$ occurs in $s-1$ pairs and $4B_s/s=2(s-1)$, we have

$$
\begin{aligned}
B_s(1-y(Q))
&=B_s-\sum_{i<j}a_i a_j+2(s-1)\sum_i\binom{a_i}{2}\\
&=\sum_{i<j}\bigl(1-a_i a_j+a_i(a_i-1)+a_j(a_j-1)\bigr)\\
&=\frac12\sum_{i<j}\bigl((a_i-a_j)^2+(a_i-1)^2+(a_j-1)^2\bigr).
\end{aligned}
$$

The sum vanishes precisely when all $a_i=1$. This identifies the full transversals as the only core cliques of price one.

For any fractional partition $x$, the edge equations give

$$
\sum_Q x_Q y(Q)=\sum_e y_e\sum_{Q\supseteq e}x_Q=\sum_e y_e.\qquad\text{Hence}\qquad
\sum_Q x_Q-\sum_e y_e=\sum_Q x_Q(1-y(Q))\ge0.
$$

The partition constructed at the start of the section attains equality, so the sum of the edge prices is $s+q^2$. Every optimum must also attain equality. Each term on the right is nonnegative, and a positive weight forces $y(Q)=1$. Conversely, our construction gives positive weight to every clique of price one. This proves both the fractional formula and the assertion about $\mathcal S(G_{s,q})$.

## 3. Two integral partitions

**The unrestricted minimum.** Taking the core as a single clique leaves $sq$ edges incident with hosts. To prove that $sq+1$ pieces are necessary, we use an incidence argument related to the pair partition theorem of de Bruijn and Erdős [7]. Keeping the row of one host in the incidence matrix gives the extra unit we need.

Fix an arbitrary integral partition with $b$ pieces. For each vertex $u$ let $r_u\in\mathbb R^b$ be its incidence vector on the pieces. Two distinct rows have inner product one if their vertices are adjacent and zero otherwise. For a core vertex $u\in C_i$, the edge $uh_i$ and an edge from $u$ to a different class cannot belong to the same piece. Hence $d_u=\langle r_u,r_u\rangle\ge2$.

Consider a linear relation among the core rows and the row of $h_1$,

$$
t r_{h_1}+\sum_{u\text{ in the core}}\alpha_u r_u=0,
\qquad S=\sum_{u\text{ in the core}}\alpha_u.
$$

Taking the inner product with $r_u$ gives

$$
(d_u-1)\alpha_u+S+t\,\mathbf 1_{\{u\in C_1\}}=0. \tag{1}
$$

The inner product with $r_{h_2}$ gives $\sum_{u\in C_2}\alpha_u=0$. On $C_2$, equation (1) says $\alpha_u=-S/(d_u-1)$. Summing there yields

$$
0=-S\sum_{u\in C_2}\frac1{d_u-1}.
$$

The sum is positive, so $S=0$. Equation (1) now gives $\alpha_u=0$ off $C_1$. The coefficients on $C_1$ therefore sum to zero as well. There they equal $-t/(d_u-1)$, and the same argument gives $t=0$. All coefficients vanish, so $b\ge sq+1$.

**The minimum using the optimal support.** The $H_i$ share no edges with one another or with any transversal. In a minimum restricted partition we may therefore take all of them. Omitting $H_i$ would leave all its edges to be taken individually.

We label the vertices of each class with the same $q$ symbols. A full transversal is a word of length $s$. Two words share an edge exactly when they agree in at least two positions. Thus the selected words form a code of minimum distance at least $s-1$. We use the pair count underlying the Plotkin bound [8].

Suppose we could choose $q+1$ words. At each position, at least two words use the same symbol. We assign that position to one such pair. No pair can receive two positions. This gives

$$
s\le\binom{q+1}{2}<2q^2,
$$

contrary to the hypothesis. The $q$ constant words attain the bound. Each covers $B_s$ edges, so each replaces $B_s$ individual edges by one piece. Of the $q^2B_s$ edges between classes, precisely $(q^2-q)B_s$ remain after taking these $q$ transversals. Including the hosted cliques gives

$$
p_{\mathrm{supp}}(G_{s,q})=s+q+(q^2-q)B_s.
$$

This proves Proposition 2.1.

## 4. Savings from blocks of different sizes

A partial transversal meets each class in at most one vertex. It extends to a full transversal by choosing one vertex in each class it misses. Proposition 2.1 therefore makes every partial transversal of size at least $k$ available for $3\le k\le s$. We may still take all $H_i$. Indeed, every allowed piece using an edge of $H_i$ lies entirely in $H_i$, so we can replace all such pieces by $H_i$.

Write $v=sq$, $W(l)=\binom l2-1$, and $M=s+q^2 B_s$. Taking the $H_i$ and covering each remaining edge separately costs $M$. A partial transversal of size $l$ replaces $\binom l2$ edges by a single piece. Consequently,

$$
p_k(G_{s,q})=M-\max_{\mathcal B}\sum_{B\in\mathcal B}W(|B|),\tag{2}
$$

where the blocks of $\mathcal B$ are partial transversals of sizes $k$ through $s$ and two distinct blocks meet in at most one vertex. This intersection condition is equivalent to edge-disjointness. Every such family extends to a partition by adding the $H_i$ and the uncovered single edges.

For blocks of one size, the incidence count underlying the second Johnson bound controls the number of blocks [4, 5]. Here a longer block earns a larger saving. We keep track of the number of vertices in excess of the minimum, counted with multiplicity.

**Lemma 4.1.** Suppose $b$ subsets of a $v$-element set have sizes between $k$ and $s$, where $3\le k\le s$, and any two meet in at most one point. If $X=\sum_B(|B|-k)$, then

$$
(k^2-v)b+kX\le v(k-1),\qquad
\sum_B W(|B|)\le bW(k)+\frac{s+k-1}{2}X.\tag{3}
$$

**Proof.** Let $d_x$ count the blocks through $x$, so that $D=\sum_x d_x=bk+X$. Each ordered pair of distinct blocks contributes at most one to $\sum_x d_x(d_x-1)$. Cauchy–Schwarz now gives

$$
D^2\le v\sum_x d_x^2
=v\left(D+\sum_x d_x(d_x-1)\right)
\le v\bigl(D+b(b-1)\bigr).
$$

If $b>0$, division by $D$ and the bound $D\ge bk$ give $D\le v+v(b-1)/k$. Substituting $D=bk+X$ proves the first inequality, which also holds for $b=0$. For the second, we sum the identity $W(l)-W(k)=(l-k)(l+k-1)/2$ and use $l\le s$. $\square$

The case $v=R^2-1$ explains the threshold. At $k=R+1$ we have $k^2-v=2k$, and (3) becomes $2b+X\le R(R-1)$. Writing $b_*=\binom R2$, we obtain

$$
b_*W(R+1)-\sum_B W(|B|)
\ \ge\ (b_*-b)\bigl(W(R+1)-s-R\bigr).\tag{4}
$$

Thus, whenever $W(R+1)>s+R$, attaining $b_*W(R+1)$ requires exactly $b_*$ blocks, all of size $R+1$. Indeed, substituting $b=b_*$ gives $X=0$. Equality in Cauchy–Schwarz forces every point to have degree $D/v=R/2$, and equality in the ordered pair count forces every pair of blocks to meet in exactly one point.

## 5. Two packings on the same core

Let $P\ge4$ be a prime power. We take

$$
R=P^2,\qquad q=P-1,\qquad s=(P^2+1)(P+1).
$$

Then $s\ge2q^2$, $v=sq=R^2-1$, and $s\le(R^2-1)/3$. In particular $W(R+1)>s+R$. We index $R+1$ columns by $\mathbb F_R\cup\{\infty\}$. Each column contains one point for each nonzero field element. Since $R-1=(P-1)(P+1)$, each column splits into $P+1$ classes of size $q$. A word that selects at most one point from each column automatically gives a partial transversal.

**Blocks of size $R$.** For each $(a,b)\ne(0,0)$ in $\mathbb F_R^2$, the entry at $t\in\mathbb F_R$ is $at+b$ and the entry at infinity is $a$. We omit the unique zero. If $a=0$, this zero occurs at infinity. Otherwise it occurs at $-b/a$.

The difference of two distinct words before omission has exactly one zero. After omission they agree in at most one column. Conversely, prescribing two nonzero entries in different columns determines the two coefficients uniquely. The $R^2-1$ blocks therefore cover every pair in distinct columns once. Within a column only pairs in different classes still need individual edges. We obtain

$$
\begin{aligned}
p_R(G_{s,q})
&\le M-(R^2-1)W(R)\\
&=s+R^2-1+(R+1)\left(\binom{R-1}{2}-\frac{(R-1)(q-1)}2\right)
=O(R^3).
\end{aligned}\tag{5}
$$

**Blocks of size $R+1$.** We now use the values of $t^2+at+b$ at finite $t$, keeping $a$ at infinity. We need $a\ne0$ and a polynomial with no root in $\mathbb F_R$. The quadratic terms cancel when two words are subtracted, so distinct words still agree in exactly one column.

For fixed $a\ne0$ the forbidden values of $b$ form the image of $t\mapsto -t^2-at$. Two arguments give the same value precisely when they are equal or sum to $-a$. The involution $t\mapsto-a-t$ has at most one fixed point, since a fixed point satisfies $2t=-a$ and $a\ne0$. Thus at least $(R-1)/2$ choices of $b$ remain for each of the $R-1$ choices of $a$. In characteristic two the involution has no fixed point, giving exactly $R/2$ choices of $b$.

**Proposition 5.1.** For the parameters above,

$$
M-\binom R2 W(R+1)\le p_{R+1}(G_{s,q})
\le M-\frac{(R-1)^2}{2}W(R+1).\tag{6}
$$

When $P$ is a power of two, equality holds on the left.

Indeed, (4) gives the lower bound for arbitrary mixtures of sizes and the quadratic words give the upper bound. In characteristic two they yield exactly $\binom R2$ blocks, attaining the bound in (4). In this case every minimizing family of transversal blocks has the incidence properties following (4). In the dual incidence structure the words become points and each core vertex gives a block of $R/2$ words. Every pair of words belongs to exactly one such block. These are the parameters of the Steiner design associated with the dual of a hyperoval [9].

| $R$ | Vertices | Edges | Upper bound for $p_R$ | Exact $p_{R+1}$ |
|---:|---:|---:|---:|---:|
| 16 | 340 | 32,640 | 1,870 | 16,015 |
| 64 | 4,680 | 8,386,560 | 119,340 | 4,179,501 |

*Table 1. Costs on the same graph without added leaves as we increase the minimum subclique size by one. The fourth column uses (5) and the fifth uses equality in (6).*

## 6. Proof of Theorem 1.1

For sufficiently large $n$, put $u=\lfloor n^{1/4}\rfloor$ and take $P$ to be the largest prime power strictly below $u$. Then $P\sim u$. Indeed, if $\psi(x)=\sum_{j\le x}\Lambda(j)$ is the summatory von Mangoldt function, the choice of $P$ gives $\psi(P)=\psi(u-1)$. The powers of two alone ensure that $P$ tends to infinity. Both arguments therefore tend to infinity, so the prime number theorem $\psi(x)\sim x$ gives the claim. In particular, $n\sim P^4=R^2$.

The number of vertices in the graph of Section 5 satisfies

$$
v+s=P^4+P^3+P^2+P\le(P+1)^4\le n.
$$

We attach $r=n-v-s=o(n)$ leaves to one core vertex. The resulting graph $G_n$ is connected and split. Each new edge belongs only to its own two-vertex clique. Thus every integral or fractional partition restricts to a partition of the original graph at cost exactly $r$ less. Conversely, every partition extends by the $r$ forced edges. The optimal support acquires just these edges, so the same cost identity holds for every $p_k$.

Now $v=R^2-1$, $s=O(P^3)$, and $q=P-1$. In particular $R=\lceil\sqrt v\rceil$. We have

$$
m=\binom v2+v+r\sim R^4/2,\qquad
M=s+q^2\binom s2\sim R^4/2.
$$

Proposition 2.1 gives $\operatorname{cp}(G_n)=P^4+r\sim n$ and $\operatorname{cp}^*(G_n)=s+q^2+r=o(n)$. Since $r=o(n)$, (5) gives $p_R(G_n)=o(m)$. In (6) the two savings are both asymptotic to $R^4/4$, so $p_{R+1}(G_n)\sim m/2$.

For the remaining limit, let $t=t_n\to\infty$, $d=\min(t,P)$, and $k=R+d$. Monotonicity gives $p_{R+t}\ge p_k$ and $k\le s$. For any family in (2), the first inequality of (3) and $k^2-v\ge dk$ give $db+X\le v$. Since $W(k)\le k^2$ and $(s+k-1)/2\le s$, we obtain

$$
\sum_B W(|B|)
\le b k^2+s X
\le v\left(\frac{R^2}{d}+2R+d+s\right)
\le R^2\left(\frac{R^2}{d}+4s\right).
$$

This is $o(R^4)$ because $d\to\infty$ and $s=o(R^2)$. Consequently $p_{R+t}(G_n)\ge M+r-o(R^4)\sim m$. Single edges give the matching upper bound, completing the proof.

The position of the threshold depends on the core size. Indeed, $n\ge(P+1)^4$ gives $\lfloor\sqrt n\rfloor-R\ge 2P+1\to\infty$. Thus replacing $R$ by $\lfloor\sqrt n\rfloor$ already puts the cost in the last regime of Theorem 1.1.

**Corollary 6.1.** For each fixed integer $t\ge1$ the same graphs satisfy

$$
\liminf_{n\to\infty}\frac{p_{R+t}(G_n)}{m}\ge 1-\frac{1}{2t}.
$$

At $t=1$ the bound is sharp by Theorem 1.1. For fixed $t\ge2$ we do not know whether the ratio converges or the bound is sharp on this family.

**Proof.** For all sufficiently large $n$, $t\le P$, so $k=R+t\le s$. Since $k^2-v=2Rt+t^2+1$, inequality (3) gives $2Rt b+kX\le R^2 k$. Hence $b\le Rk/(2t)$ and $X\le R^2$. Using $W(k)\le k^2/2$ in the second part of (3) gives

$$
\sum_B W(|B|)\le \frac{R(R+t)^3}{4t}+sR^2
\le \frac{R^4}{4t}+3sR^2.
$$

The last step uses $(1+x)^3\le 1+7x$ for $x=t/R\in[0,1]$ and $R\le s$. Subtracting this saving from $M+r$, dividing by $m\sim R^4/2$, and using $s=o(R^2)$ proves the claim. $\square$

The exact minimum at $R$ is also open.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo, and Benjamín for their love, patience, and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex, by OpenAI, was used to explore and check arguments and to prepare the manuscript. Claude, by Anthropic, and Gemini, by Google, were used to review the arguments and the manuscript.

Certo [10] was used to check polynomial identities and inequalities. Python was used to check the finite examples in Table 1. These computations informed the development of the arguments. Finite checks were not treated as proofs of universal statements.

The author remains responsible for the arguments, citations, code, and presentation. No AI system is listed as an author.

## References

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

## Appendix A. Lean formalization

### A.1. Reading the result

The main declaration `Transition.transition` chooses one graph `witnessGraph n` and one threshold `R n` for each order. The order, split property, and connectedness hold for all sufficiently large $n$. The limit $R^2/n\to1$ gives $R\sim\sqrt n$ since the threshold is nonnegative. The edge count, both ordinary costs, and every restricted cost refer to the same graph.

The predicate `Transition.allow` admits a single edge, a whole supported clique, or a subset of a supported clique with at least $k$ vertices. A supported clique must have strictly positive weight in a feasible partition attaining the fractional minimum. Only the third alternative is subject to the size threshold. The predicate `Transition.legal` also requires exact integral coverage. The minimum `Transition.price` is taken over natural costs. A partition into individual edges always exists.

The limits for the three restricted costs have denominator $m$. The last holds for every sequence $t_n\to\infty$ after fixing the graphs. The separate declaration `Transition.jump` changes the denominator to $n^2$ and proves

$$
\lim_{n\to\infty}\frac{p_{R+1}(G_n)-p_R(G_n)}{n^2}=\frac14.
$$

The ordinary gap divided by $n$ tends to one. The files `06_proof_ledger/ledger-en.md` and `06_proof_ledger/ledger-es.md` identify the declarations for the finite estimates and the passage to all large orders. The incidence interpretation in terms of hyperovals and the literature comparisons are explanatory.

The declaration `Transition.fixedFinite` bounds the saving for $1\le t\le P$. For Corollary 6.1, `Transition.fixedOffset` proves that every real $y<1-1/(2t)$ eventually lies below the ratio. The declarations `Transition.floorRoot` and `Transition.supportLimit` prove the limits at $\lfloor\sqrt n\rfloor$ and for whole supported cliques with single edges, respectively.

The rigidity statements `SplitSupport.rigidSizes` and `SplitSupport.rigidIncidence` concern abstract block families. The article applies them to the extracted blocks. Averaging optimal solutions and interpreting the dual design are arguments in the text. Table 1 is checked separately in Python.

### A.2. Conventions in the proof

The dual argument scales prices by $s(s-1)$. The functions `rep` and `cross` count ordered pairs within and between classes. The function `legs` counts each host incidence once. The weight assigned to a full word is $q^2/q^s$. In the rank proof, sign comparisons replace the two divisions by positive diagonal terms in Section 3.

The code selects an ordered colliding pair at each position. This gives $s\le q(q+1)$, which already contradicts $s\ge2q^2$ for $q\ge2$. The text uses unordered pairs. Both proofs yield the same maximum of $q$ whole transversals.

### A.3. Source freeze

The repository directory `05_formalization` contains `split-clique-rounding-lean-v1.0.zip`. Each manuscript PDF includes the archive as an attachment. The archive contains 35 Lean files, the toolchain and Lake configuration files, and the dependency manifest. It also includes the replay script, two license files, and a provenance note. The SHA-256 digest of the ZIP is

`9bbb3c85653be5c8d015eb09e75902aa2c40b98a9049d15328c46bca53c28040`.

The freeze uses Lean 4.35.0, compiler revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. External compiled dependencies are excluded. The file `FREEZE.json` lists source hashes, the imported modules, the versions of the cached dependencies, and the evidence for the build.

Lake builds three targets by default. The mathematical entry point `Transition` imports `Transition.Identity`, `Transition.Rigidity`, `Transition.Physical`, and `Transition.Profile`. Both `Audit` and `Consequences` import `Transition`. The former prints statements, definitions, and axiom dependencies. The latter proves the four additional results in A.1 and reports their axioms.

### A.4. Reproduction and provenance

With Elan and Git installed, run the following commands at the root of the extracted archive or in `05_formalization/lean`. The file `lake-manifest.json` pins Mathlib and its dependencies.

`lake exe cache get`

`lake build`

Of the 35 Lean files, 34 form the base audited by `Audit.lean`. The remaining file, `Consequences.lean`, adds four checks to the original 147. The reports in `02_validation/v1.0` list only `propext`, `Classical.choice`, and `Quot.sound` across all 151 queries. The optional `replay.py` driver accepts a prebuilt dependency directory.

The graph definitions and counting lemmas come from Split Gap I, Palomar `PALOMAR-2026-11-22-000012`, version 1. The proof of `WeakPNT` comes from six adapted modules of the collaborative PNT+ project, reference [11] of the article. The source notes document both revisions and the adaptations. No unproved estimate on the distribution of primes enters the argument.
