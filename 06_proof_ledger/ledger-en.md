# Proof ledger for A One-Vertex Threshold for Rounding Clique Partitions of Split Graphs

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · <https://orcid.org/0009-0003-6068-4096>

Preprint 1.0 · December 26, 2026

DOI <https://doi.org/10.5281/zenodo.25645822> · [PDF](ledger-en.pdf) · [LaTeX](ledger-en.tex)  
<https://github.com/jtraverso/split-clique-rounding>

## 1. The finite graph

**Proposition 2.1.** Under $q\ge2$ and $s\ge2q^2$, the fractional construction saturates the dual bound. The equality cases identify every possible column in an optimal support. Keeping one host row in the rank argument gives the unrestricted integral minimum. Counting colliding pairs of words bounds the number of full transversals that can coexist.

`Note.fractional` · `Note.support_iff` · `Note.integral` · `Note.restrictedValue`

**Identity (2).** For $3\le k\le s$, completing any feasible family gives an upper bound on the price. Conversely the savings of a legal partition cannot exceed the maximum over the extracted blocks. Lean expresses attainment as a greatest element of the set of feasible savings.

`Transition.feasible` · `Transition.extract` · `Transition.packingIdentity`

## 2. The critical order

**Lemma 4.1 and (4).** The incidence estimate charges the excess length of each block. When $v=R^2-1$ and $k=R+1$, the budget becomes $2b+X\le R(R-1)$. With $W(R+1)>s+R$, attaining the upper bound on savings forces every size to equal $R+1$, every degree to equal $R/2$ and each pair of distinct blocks to meet once.

`SplitSupport.incidence` · `SplitSupport.mixedSavings` · `SplitSupport.critical` · `SplitSupport.rigidSizes` · `SplitSupport.rigidIncidence`

**Proposition 5.1.** For a prime power $P\ge4$ we use $R=P^2$. Linear words attain the construction cost in (5), an upper bound for the minimum. Root-free quadratics yield the upper bound in (6). The incidence estimate supplies its lower bound even when sizes vary. In characteristic two the two constructions needed for the comparison have $R^2-1$ and $\binom R2$ blocks, respectively. Only the latter is certified optimal for the corresponding objective.

`Transition.linearSize` · `Transition.quadSize` · `Transition.badCount` · `Transition.goodCount` · `Transition.recover` · `Transition.design` · `Transition.attainable` · `Transition.lower` · `Transition.exactEven`

## 3. From prime powers to every large order

**Choice of parameters.** The largest prime power strictly below $u=\lfloor n^{1/4}\rfloor$ gives equal summatory von Mangoldt functions at $P$ and $u-1$. The weak prime number theorem gives $P^4/n\to1$. The formal proof uses strict upper limits in the sums.

`WeakPNT` · `Transition.parSpec` · `Transition.equalSum` · `Transition.rootRatio` · `Transition.scale`

**Exact order.** Every added leaf forces an edge in every partition. Removing those edges preserves optimality on the original graph and leaves the support condition on all old cliques unchanged. This gives the same additive correction for the ordinary and restricted costs.

`Note.Pad.padCP` · `Note.Pad.padFrac` · `Note.Pad.oldOpt` · `Transition.pricePad` · `Transition.graphData` · `Transition.data`

**Theorem 1.1.** The two constructions and the critical lower bound give the first two limits. For diverging $t$, monotonicity permits the smaller offset $\min(t,P)$ before applying the incidence bound. Normalizing by the edge count gives the third limit. Subtracting the first two limits and using $m/n^2\to1/2$ gives the jump.

`Transition.lowCost` · `Transition.midCost` · `Transition.highCost` · `Transition.normPrice` · `Transition.cpLimit` · `Transition.gapLimit` · `Transition.transition` · `Transition.jump`

**Corollary 6.1 and the two other thresholds.** The finite estimate bounds the loss from $M$. The asymptotic estimate divides by the actual number of edges after padding. Taking the integer square root of the graph order or forbidding partial blocks gives limiting ratio one.

`Transition.fixedFinite` · `Transition.fixedOffset` · `Transition.floorRoot` · `Transition.supportLimit`

**Scope.** The table is checked independently at $R=16,64$. Additional computations at $R=25,49$ check the odd-characteristic bounds. The limiting profile for fixed $t\ge2$ and the exact minimum at $R$ remain open in this analysis.
