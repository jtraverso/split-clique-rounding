# Reproducing the edition

Run these commands from the repository root, with Python 3.10 or later and PyMuPDF installed.

```
python -B 03_reproducibility/verify_edition.py
python -B 03_reproducibility/verify_examples.py
```

The first command checks the archive against its hashes and recorded compiler output, both languages against one another, the LaTeX sources against Markdown, the PDF metadata, fonts, links and attachments, the example computations and the edition manifest. The second runs just the four finite examples with the Python standard library.

## Lean

From a checkout with Git and Elan installed, run

~~~sh
cd 05_formalization/lean
lake exe cache get
lake build
~~~

The [source ZIP](../05_formalization/split-clique-rounding-lean-v1.0.zip) embedded in each manuscript has the same project at its root. The last two commands work there as well. The [manifest](../05_formalization/lean/lake-manifest.json) pins the nine dependency revisions. The cache command retrieves prebuilt dependencies. The default build requests three targets.

| Target | Coverage |
|---|---|
| Transition | Theorem 1.1 and the jump |
| Audit | Imports Transition and emits 147 axiom reports |
| Consequences | Imports Transition and checks the four additional statements, including Corollary 6.1 |

Building Transition alone omits the other two targets. The [Lake transcript](../02_validation/v1.0/lake-build.log) records the combined build. Linter diagnostics are retained. We first built from the sources with the cache restricted to their imports, then ran the full [cache command](../02_validation/v1.0/lake-full-cache.log) and [default build](../02_validation/v1.0/lake-full-build.log) in the same checkout. The nine dependencies were available locally at the pinned revisions.

For an offline replay with a populated dependency directory and Mathlib checked out at the detached revision in [FREEZE.json](../05_formalization/FREEZE.json), the alternative command from the project directory is

~~~sh
python -X utf8 replay.py PATH_TO_LAKE_PACKAGES
~~~

## Typesetting

Use a separate working copy with Tectonic and a local cached bundle containing the packages in [preamble.tex](preamble.tex). Run

```
python -B 03_reproducibility/build_preprint.py
```

This command regenerates the four TeX files from Markdown and compiles each twice. It attaches the source ZIP to the two manuscript PDFs and checks that the pages have not changed in the process. It also replaces the compiler logs and build records in that copy. Binary PDF and log timestamps can change. Verify the recorded file hashes on an unmodified copy before rebuilding.

## Supplementary checks

The recorded [base build](../02_validation/v1.0/lean-build.log) covers 34 modules. The [four additional reports](../02_validation/v1.0/lean-consequences.txt) use the same compiled mathematical sources. The replay command above checks both layers in order. The combined archive contains the supplementary Lean source and the extended driver.

For the optional polynomial verification, install certo-math 0.40.0. The following command checks both supplied certificates and repeats the HTTP checks on the ten public references. Omit either flag for a local or a certificate-free run.

~~~text
python -B 03_reproducibility/verify_edition.py --certo --live
~~~

The specification in margin.py sets x to the reciprocal of the prime power and bounds twice x⁴ times the strict margin W(R+1)−s−R below by 17/64 on the interval from zero to one fourth. The specification in cubic.py uses x=t/R and checks 1+7x−(1+x)³ on the unit interval. The finite graph examples use only the standard library.
