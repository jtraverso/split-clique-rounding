# Internal editorial review · Preprint 1.0

**EDITORIALLY_READY** · Preprint 1.0. Internal audit completed on December 26, 2026. The author authorized public release.

## Scope and evidence

The edition before final copyediting is the comparison baseline. The [semantic record](semantic-diff.json) gives its digest, the new digest, a review of the changes and the protected statements. The two manuscripts with Appendix A and the two proof ledgers are delivered in Markdown, LaTeX and PDF. The family acknowledgment follows the author's [bipartization preprint](https://github.com/jtraverso/tuza-bipartization/tree/v1.0). The disclosure identifies the tools used for this article. The attached Lean archive follows the author's [Split Gap III edition](https://github.com/jtraverso/split-clique-partition-gap/tree/main/preprints/SPLITGAPIII).

## Mathematical review

| Protected statement | Check performed | Result |
|---|---|---|
| Theorem 1.1 | The same sequence works for every diverging offset. Costs are divided by the edge count before taking the jump relative to the square of the order. | PASS |
| Proposition 2.1 | Every optimal column is tight. The explicit fractional solution gives positive weight to every tight column. The core rows together with one host row give the integral lower bound. | PASS |
| Identity (2) | Completion and extraction are both valid for the full interval of thresholds from 3 through s. The host cliques may be retained whole. | PASS |
| Lemma 4.1 | The ordered-pair count charges extra length. At the critical order, equality in both counts forces the intersection and degree requirements. | PASS |
| Proposition 5.1 | The two word constructions realize partial transversals. The upper bound at R is distinguished from equality at R+1 in characteristic two. | PASS |
| Exact order | The largest prime power is strictly below the integer fourth root. Each leaf forces exactly one edge, so the same correction applies at every threshold. | PASS |

The proof of Corollary 6.1 uses the mixed savings estimate with k = R+t. Bounding the number of blocks and the excess separately gives a saving at most R⁴/(4t)+3sR². The four new statements, including the normalization by the actual edge count, are [recorded separately](lean-consequences.txt). Sharpness at fixed offsets greater than one and the exact minimum at R are open. The estimate on the unrestricted gap refers to the constructed graphs. The [literature review](PRIORITY.md) explains the attribution of the incidence argument and the scope of the search. No priority claim was added.

## Change control

| Location | Change | Semantic effect |
|---|---|---|
| Title page | Keywords, MSC codes, reserved DOI, and repository | Metadata only |
| Sections 1 and 3 | Explained support restrictions as a model for trimming overlapping cliques and identified the classical packing obstruction | Exposition |
| Section 4 | Spelled out the equality argument after (4) | Same conclusion and hypotheses |
| Sections 5 and 6 | Qualified the geometric interpretation and explained divergence of the prime power and the effect of padding | Same theorem and Corollary 6.1, with P denoting the prime power |
| End matter | Added the Lake build instructions in Appendix A, cited Chen, Erdős, and Ordman in [1], and clarified the disclosure | No additional dependency |

The opening defines admissibility before stating the cost jump. The text uses American English. The Spanish version follows the terminology of the earlier split graph papers. One table compares costs on the same graph. The proof ledger carries the declaration names. A final review covered paragraph flow, quantifiers, the distinction between whole and additional cliques, equality claims, and attribution. There are no unresolved mathematical content queries.

## Artifact review

* [Bilingual comparison](BILINGUAL_QA.json) checks all formulas in order, normalizing words inside mathematical text, plus the source identifiers, theorem labels, table, equation numbers and bibliography.
* [PDF review](PDF_QA.json) covers every rendered page. The final check compared the rendered pixels with the pages inspected during proofreading. Each compiler transcript includes two runs from the corresponding TeX. The local Fontconfig diagnostic about the default configuration was nonfatal. The fonts are embedded and no missing glyphs or overfull boxes were found.
* [Formal record](../../05_formalization/FREEZE.json) lists the compiler and dependency revisions, source hashes and imports. The [default Lake build](lake-build.log) compiled Transition, Audit, and Consequences in an isolated project with the pinned sources of nine dependencies. The 147 entries in Audit and four in Consequences were matched by name against the axiom reports. The [transcript](lean-build.log) retains linter warnings about unused variables in inherited modules.
* [Finite checks](examples.log) are independent of the Lean compilation. They cover two even and two odd field orders. The two printed rows were checked against both editions.

* [Link checks](LINKS.json) record the final destinations of all eleven public references. The verifier checks print visibility of each PDF destination as well as link annotations.
* [Certo checks](certo.log) certify the strict margin and the cubic estimate. The [Lean transcript for the extension](lean-consequences.txt) reports four additional checks using the same base sources. Appendix A states the scope of the abstract rigidity results.

The [edition manifest](../../04_integrity/SHA256SUMS) covers all distribution files except itself. The release ZIP has a separate digest. The DOI reservation records its status at the time of the audit.
