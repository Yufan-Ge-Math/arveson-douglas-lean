# The weak Schatten endpoint for homogeneous Drury–Arveson quotients

**Yufan Ge** · [Manuscript (PDF)](manuscript/Weak_Schatten_Endpoint_Homogeneous_Drury_Arveson_Quotients.pdf) · [LaTeX source](manuscript/Weak_Schatten_Endpoint_Homogeneous_Drury_Arveson_Quotients.tex) · [Theorem 1.1 in Lean](review/ManuscriptTheorem.lean)

Let $I$ be a proper homogeneous ideal in the complex polynomial ring in $d$ variables. Write $Q_I$ for the orthogonal complement of its closure in the scalar Drury–Arveson space, $R_i$ for the coordinate multipliers compressed to $Q_I$, and $m$ for the Krull dimension of the quotient ring. Theorem 1.1 gives a constant $C_I$ such that, when $m>0$,

$$
s_N([R_i,R_j^*])\le C_I N^{-1/m}
\qquad(1\le i,j\le d,\ N\ge1).
$$

In particular, every coordinate commutator belongs to the Schatten class $\mathcal S^p$ for each real $p>m$. In dimension zero, $Q_I$ is finite dimensional. The hypothesis includes nonradical homogeneous ideals.

## Where to read the proof

1. Start with Theorem 1.1 in the PDF. The operator estimate reduces to a projected gradient. The next three sections construct local division estimates and a global correction. The final section of the main text passes from weighted division to singular values.
2. Compare the definitions and quantifiers using the [statement comparison](review/statement-comparison.md). In particular, the index $k$ in Lean starts at zero, so the singular value numbered $N$ in the manuscript corresponds to $k=N-1$.
3. The [core theorem](mathlib/ADMath/VerifiedHomogeneous.lean) discharges the analytic hypothesis. For the global correction, the formal proof follows the affine construction in Appendix A. The alternative analytic derivation in the main text and the historical discussion are matters for mathematical review.
4. The [spectral identification](checks/CompletedSpectralTheorem.lean) relates approximation numbers to the singular values of the same commutators, with multiplicity. The [manuscript-facing theorem](review/ManuscriptTheorem.lean) then places one constant before both coordinate indices and gives the estimate for every positive $N$.

## Reproduce the Lean checks

Install Git, Python 3.9 or later, and the [elan toolchain manager](https://github.com/leanprover/elan). Start at the repository root, in a fresh checkout. On Windows a short checkout path is convenient. The [toolchain file](lean-toolchain) selects Lean 4.19.0. The [Lake manifest](lake-manifest.json) pins the external packages, including mathlib at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The directory `mathlib/ADMath/` in this repository contains **paper-specific** sources. Lake downloads the external mathlib checkout under `.lake/packages/mathlib/`.

First check the file digests. Then fetch the external dependencies and their compiled cache. Run the three verification scripts **in order**, in a new build directory. Each command must return exit code zero before proceeding.

**PowerShell**

```powershell
python -X utf8 check_integrity.py
lake exe cache get
$compiler = (elan which lean).Trim()
$mathlib = (Resolve-Path '.lake/packages/mathlib').Path
python -X utf8 verify.py --lean $compiler --mathlib $mathlib --require-paper --jobs 4 --output build/recheck
python -X utf8 verify_supplement.py --lean $compiler --mathlib $mathlib --build build/recheck
python -X utf8 verify_manuscript.py --lean $compiler --mathlib $mathlib --build build/recheck
```

**Linux or macOS**

```sh
set -e
python3 -X utf8 check_integrity.py
lake exe cache get
compiler="$(elan which lean)"
mathlib="$PWD/.lake/packages/mathlib"
python3 -X utf8 verify.py --lean "$compiler" --mathlib "$mathlib" --require-paper --jobs 4 --output build/recheck
python3 -X utf8 verify_supplement.py --lean "$compiler" --mathlib "$mathlib" --build build/recheck
python3 -X utf8 verify_manuscript.py --lean "$compiler" --mathlib "$mathlib" --build build/recheck
```

The first script compiles both project libraries from source, audits the library theorems and checks `verifiedPaperTheorem`. The second compiles the spectral development, audits its theorem dependencies and replays the core library declarations in the Lean kernel. The third compiles `ADMath.ManuscriptReview.theorem_one_one` and checks its axiom dependencies. New logs appear in `build/recheck/`. A conventional `lake build` builds the library targets. Use all three scripts to check the manuscript entry.

## Verification records

| Record | What it records |
| --- | --- |
| [Core build](verification/strict/verification.json) and [core theorem log](verification/strict/logs/PaperTheorem.txt) | The clean build on 2026-11-28 compiled 250 project modules from source. External dependency objects were reused at the pinned revisions. |
| [Kernel replay](verification/supplement/KernelReplay.txt) and [supplemental checks](verification/supplement/verification.json) | The kernel replay checked 5,409 safe declarations, including 4,004 theorems in the two core libraries. The spectral modules have separate compiler and axiom checks. |
| [Manuscript entry](verification/review/verification.json) and [compiler output](verification/review/ManuscriptTheorem.txt) | The checked statement uses one constant for all coordinate pairs. Its transitive axiom list is `propext`, `Classical.choice`, and `Quot.sound`. |
| [Manuscript comparison](verification/manuscript.json) and [entry recheck](verification/package-check.txt) | The included 17-page manuscript agrees with the clean-build manuscript through Appendix A. The record gives the source and PDF digests. The packaging run recompiled the core and manuscript theorem entries against the clean-build objects. |
| [Dependency revisions](verification/dependencies.json) and [warnings](verification/lean-warnings.json) | Pinned external revisions and the 28 nonfatal warnings from the recorded build. |
| [File digests](SHA256SUMS) | SHA-256 of each distributed file other than the digest list itself. The repository preserves file bytes across platforms. |

The source tree contains 261 Lean files, including the independent review entry. To review the correspondence with the theorem as printed, read the [definitions and statement comparison](review/statement-comparison.md) alongside the [formal declaration](review/ManuscriptTheorem.lean).

## Typeset the manuscript

The LaTeX source includes its bibliography. From `manuscript/`, run the following command twice to resolve cross-references, using a TeX installation with the packages listed in the preamble.

```sh
pdflatex -interaction=nonstopmode -halt-on-error Weak_Schatten_Endpoint_Homogeneous_Drury_Arveson_Quotients.tex
```
