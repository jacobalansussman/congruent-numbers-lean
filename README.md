# Congruent numbers under weak BSD in Lean 4

**Conditional theorem.** Fix a natural number $n>0$ that is squarefree and has remainder $5$, $6$ or $7$ modulo $8$. Assuming weak Birch–Swinnerton-Dyer for $E_n\colon y^2=x^3-n^2x$ over $\mathbb Q$, there exist **positive rationals** $a,b,c$ with $a^2+b^2=c^2$ and $ab/2=n$.

[Theorem and proof](CongruentNumbers/MellinMain.lean) · [Definitions](CongruentNumbers/Basic.lean) · [Paper](paper/congruent_paper.md) · [pdfLaTeX source](paper/main.tex) · [Offline HTML](paper/congruent_paper.html)

The theorem is in namespace `CongruentNumbers`.

```lean
theorem congruent_of_mod_eight_of_weakBSD {n : ℕ} (hn0 : 0 < n) (hn : Squarefree n)
    (hmod : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
    (hbsd : WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve n)) :
    IsCongruentNumber n
```

Here `WeakBSD` requires a single meromorphic $L$ on $\mathbb C$ agreeing with `E.LSeries` for $\operatorname{Re}s>3/2$ and having `meromorphicOrderAt L 1` equal to `Module.finrank ℤ E.Point` in `WithTop ℤ`. The input `hbsd` concerns just this curve. It remains in the theorem even when the axiom listing contains only standard Lean axioms.

## How the proof works

1. [Algebraic](CongruentNumbers/Algebraic.lean) converts positive finrank to an affine point with $y\ne0$ and then a triangle. Only that direction is needed.
2. [HeckeDirichlet](CongruentNumbers/HeckeDirichlet.lean) groups multiplicative Gaussian weights by norm. [QuarticJacobi](CongruentNumbers/QuarticJacobi.lean) handles split primes. [LocalReduction](CongruentNumbers/LocalReduction.lean) treats the bad primes, including $2$. [EulerMatch](CongruentNumbers/EulerMatch.lean) identifies every coefficient with `E.LFunction k`.
3. [DFT2D_Full](CongruentNumbers/DFT2D_Full.lean) and [ThetaGlobalFE](CongruentNumbers/ThetaGlobalFE.lean) give the transformation with sign $-1$ in the three specified classes.
4. [MellinMain](CongruentNumbers/MellinMain.lean) constructs an entire function vanishing at $1$. It proves agreement with `E.LSeries` for $\operatorname{Re}s>4$. The common half-plane gives equality with the BSD witness on a punctured neighborhood of $1$, hence equality of orders. The assumed rank equation yields positive finrank.

The definitions `HasseWeil.HasMeromorphicContinuation` and `WeierstrassCurve.Affine.NumberField.WeakBSD` in `CongruentNumbers/Basic.lean` match [the Apache-2.0 BSD challenge interface at `25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/BSD.lean) (derived from The Formal Conjectures Authors; see [NOTICE](NOTICE)). This project defines its own interface. A build linking an unconditional BSD theorem has not been performed. The theorem supplies no decision procedure for the general congruent number problem.

## Reproducing the checks

Use Git, [elan](https://github.com/leanprover/elan), Bash and Python 3.9 or later. Start from a clean checkout at the commit you want to check. Run the following from the directory containing `lakefile.toml`. The project pins Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```bash
# Bootstrap only if the snapshot lacks its lockfile.
if [ ! -f lake-manifest.json ]; then lake update; fi
lake exe cache get
bash scripts/verify.sh 2>&1 | tee verification.log
test "${PIPESTATUS[0]}" = 0
```

Run this block in Bash. On Colab, start the cell with `%%bash` and change into the project root first. The cache command is optional. Prefer the original build manifest when available. For the first release, review the resolved revisions, rebuild and commit `lake-manifest.json`. On later checkouts keep the committed manifest. Resolving a missing manifest today cannot attest to an earlier transitive environment.

The script checks both pins, builds the root, re-elaborates each proof source under both strict options, checks the expected implication, prints its axioms and runs fresh replay. Its source scan is only a text check. Save the command log with the commit, toolchain versions and manifest. Challenge files, if present in a separate registry preparation, have their own checks and are excluded from the proof scan.

## Verification record

For the reviewed 18-file, 5,344-line source snapshot, the author reports a Colab build with `-DautoImplicit=false -DwarningAsError=true`, no `sorry`, `axiom`, `unsafe`, `implemented_by` or `native_decide`, and this result for the main theorem.

```text
[propext, Classical.choice, Quot.sound]
```

The author reports exit status 0 for `leanchecker --verbose --fresh CongruentNumbers`. Recheck any new revision separately. No registry result or unconditional composition is claimed here.

## Paper and sources

Run `(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)` for the PDF. Run `python3 scripts/render_paper.py` to refresh both reading editions with pdfLaTeX and Poppler's `pdftocairo` on PATH. The renderer is specific to this manuscript. The HTML contains embedded vector equations and opens offline after download. The Markdown uses GitHub math syntax.

For the classical sign argument and background see [Stephens (1975)](https://doi.org/10.1112/blms/7.2.182) and [Tian (2014), introduction](https://intlpress.com/site/pub/files/_fulltext/journals/cjm/2014/0002/0001/CJM-2014-0002-0001-a004.pdf). The paper lists the remaining sources.
