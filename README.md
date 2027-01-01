# A One-Vertex Threshold for Rounding Clique Partitions of Split Graphs

**Juan Pablo Traverso Gianini · Preprint 1.0 · December 26, 2026**

[ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096) · [DOI 10.5281/zenodo.25645822](https://doi.org/10.5281/zenodo.25645822) · [Read on alphaXiv](https://www.alphaxiv.org/abs/2612.split-graphs-clique-partition-rounding) · [Edition record](PUBLICATION_INDEX.json) · [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000179&version=1)

An optimal fractional partition assigns each edge total weight one. Suppose we round it using whole cliques from any optimal support, single edges, and subcliques of supported cliques with at least $k$ vertices. How much can one additional vertex in the size requirement cost?

On connected split graphs of every sufficiently large order $n$, we exhibit a threshold $R\sim\sqrt n$ at which the answer is $(1/4+o(1))n^2$. On the same graphs, the unrestricted integrality gap is asymptotic to $n$.

## Un umbral de un vértice en el redondeo de particiones de aristas en cliques de grafos split

Las cliques enteras de cualquier soporte óptimo y las aristas individuales están siempre permitidas. Si exigimos un vértice más en las subcliques adicionales, el coste mínimo puede aumentar en $(1/4+o(1))n^2$. La brecha del problema sin restricciones es asintótica a $n$ en esos mismos grafos.

| Document | English | Español |
|---|---|---|
| Manuscript · Artículo | [PDF](01_manuscript/support-en.pdf) · [Markdown](01_manuscript/support-en.md) · [LaTeX](01_manuscript/support-en.tex) | [PDF](01_manuscript/support-es.pdf) · [Markdown](01_manuscript/support-es.md) · [LaTeX](01_manuscript/support-es.tex) |
| Proof ledger · Registro de pruebas | [PDF](06_proof_ledger/ledger-en.pdf) · [Markdown](06_proof_ledger/ledger-en.md) · [LaTeX](06_proof_ledger/ledger-en.tex) | [PDF](06_proof_ledger/ledger-es.pdf) · [Markdown](06_proof_ledger/ledger-es.md) · [LaTeX](06_proof_ledger/ledger-es.tex) |

## Formal proof and checks · Prueba formal y comprobaciones

[Lean project](05_formalization/lean) · [Lean source ZIP](05_formalization/split-clique-rounding-lean-v1.0.zip) · [Freeze](05_formalization/FREEZE.json) · [Audit](02_validation/v1.0/AUDIT_RESULT.json) · [Build log](02_validation/v1.0/lean-build.log) · [Reproduction](03_reproducibility/README.md) · [SHA-256](04_integrity/SHA256SUMS)

Theorem 1.1 is formalized as `Transition.transition`. The declaration `Transition.jump` gives the limit for the difference of the two consecutive costs. Appendix A documents the Lean formalization. Both manuscript PDFs include the source archive. Corollary 6.1 gives a lower limit of at least $1-1/(2t)$ for each fixed positive integer $t$. The [four additional statements and their axioms](02_validation/v1.0/lean-consequences.txt) include this estimate, the integer square root threshold and the whole-support limit. The combined audit covers 151 declarations with Lean 4.35.0.

El Teorema 1.1 y el salto de coste se verifican en Lean 4.35.0. El archivo adjunto en las dos versiones del artículo coincide con el ZIP de las fuentes. El Apéndice A documenta la formalización. El Corolario 6.1 acota el límite inferior para cada desplazamiento fijo. El registro de pruebas identifica los resultados formales y su alcance.

The [standalone comparison project](https://github.com/jtraverso/split-clique-rounding-lean/tree/7b9fd8c65d4f57ffc4d0961227470e747921ce67) presents the main theorem and its consequences as a single challenge. The archive here contains the proofs without a challenge placeholder. See [Appendix A](01_manuscript/support-en.md#appendix-a-lean-formalization) for the correspondence and the [Lake build record](02_validation/v1.0/lake-build.log) for all three default targets.

The earlier [Split Gap series](https://github.com/jtraverso/split-clique-partition-gap) studies the unrestricted gap and stability under deletions. This note studies a restriction on the cliques available for rounding.

[Attribution and licenses](COPYRIGHT.md) · [How to cite](CITATION.cff)
