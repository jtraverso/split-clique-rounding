# Bibliographic scope

The comparison concerns minimum exact partitions drawn from the union of optimal fractional supports, single edges and subcliques subject to a minimum order. The contribution is the transition between consecutive thresholds on one sequence of connected split graphs. The fixed-offset estimate in Corollary 6.1 uses the same incidence argument. It makes no claim of sharpness beyond offset one.

## Related results

| Source | Point of comparison | Editorial decision |
|---|---|---|
| [Chen, Erdős and Ordman](https://ordman.net/MathResearch/CEOClique_Parts.pdf) | Extremizing unrestricted clique partition numbers on split graphs. | Reference [1], pp. 21–30 in the 1994 proceedings. The introduction distinguishes the unrestricted extremal problem from the support restriction. |
| [Balogh, He, Krueger, Nguyen and Wigal, Theorem 1.10, §3 and Proposition 5.3](https://arxiv.org/pdf/2412.05522) | Unit costs give a uniform subquadratic error for unrestricted exact decompositions. The binary word example concerns covers. | Retain [2]. The new quadratic difference compares two restricted minima, and the example has linear ordinary gap. |
| [Traverso Gianini, Split Gap I](https://doi.org/10.5281/zenodo.24408988) | The earlier lower bound concerns the ordinary gap. The finite model here uses a full transversal solution for the multipartite residual. | Retain [3]. Parts II and III concern stability and host recovery. |
| [Stinson, Bulletin of the ICA 8 (1993), 86–92](https://cs.uwaterloo.ca/~dstinson/papers/J127.pdf) and [publication list](https://cs.uwaterloo.ca/~dstinson/publist.html) | The second Johnson bound and its explicit forms estimate the number of uniform packing blocks. | Credit the incidence method. The manuscript keeps the excess length and charges it against the weighted saving. |
| [Burgess, Danziger, Horsley and Javed, version 2, §§1 and 3](https://arxiv.org/pdf/2410.22607) | Large uniform block packings, including the second Johnson bound and its generalization. | Closest counting framework located. A bound on the number of blocks alone cannot be multiplied by the saving at the smallest size to bound larger blocks. |
| [Tonchev, §1](https://arxiv.org/pdf/1606.00697) and [O'Keefe and Penttila](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/polynomials-for-hyperovals-of-desarguesian-planes/BC224B5D695EBDBE35D8C135AE91AB35) | Maximal arcs, duality and hyperovals. The even-order incidence parameters belong to classical finite geometry. | Credit the context. The paper proves the finite packing directly. No new code, arc or incidence inequality is claimed as a standalone discovery. |
| [PNT+ at 127b50e](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea) | The auxiliary limit uses the summatory von Mangoldt function. | Cite the formal source. Ordinary weak PNT suffices. No primes in short intervals or arithmetic progressions are assumed. |


The registered [Split Gap I formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000012&version=1) supplies the graph definitions and counting identities. Its statements address the ordinary gap. Appendix A and [dependency record](../../05_formalization/DEPENDENCIES.md) identify exactly what is reused.

The literature review establishes context for the claims in the paper. It does not certify priority. The [link report](LINKS.json) records the eleven bibliography destinations and the Crossref record for [2].

## Scope of the rounding model

The parameter in Section 1 measures the best exact partition obtainable from a specified collection of pieces. Overlap removal by vertex deletion motivates the definition. The paper does not claim that the algorithm of [2] or a particular implementation of the nibble is constrained to that collection. Theorem 1.10 and Proposition 5.3 were checked in the [authors’ text](https://arxiv.org/pdf/2412.05522). Reference [4] was checked against the first page of Stinson’s paper. The counting transition is classical. The paper identifies the optimal support on the constructed graphs and accounts for the weighted saving at mixed sizes.

The [MSC 2020 index](https://msc2020.org/MSC_2020.pdf) assigns graph edge partitions to 05C70, packing and covering to 05B40, and linear programming to 90C05.
