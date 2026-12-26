# Formal inputs

The [source freeze](FREEZE.json) identifies every archive member, direct module imports, compiler and dependency revisions. The source archive includes no compiled products. The replay uses a prebuilt Mathlib and its dependencies.

* [Split Gap I](https://github.com/jtraverso/split-clique-partition-gap/tree/ccb5444b2ecdff9de1d6221133633a25a224953d) is the author's earlier work, [Palomar 2026-11-22-000012, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-22-000012&version=1). The archive retains GraphBase/Clique/Partition.lean, GraphBase/Clique/CliqueSets.lean and GapExtremal/Defs.lean. GapExtremal/Count.lean uses the first 95 lines of Completion.lean with a narrower tactic import. GraphBase records the earlier partition definitions from Erdős 81, Paper VI.
* [Prime Number Theorem and More](PNT-SOURCE.md) supplies the formal prime number theorem. The audit checks WeakPNT itself. The analytic input concerns the ordinary summatory function over prime powers.
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) provides the base library for Lean 4.35.0.

The Palomar identifier above refers only to Split Gap I. The present article has its own [source archive](split-clique-rounding-lean-v1.0.zip).
