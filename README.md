# Erdős Problem #107: Constructive Signotope Packets, Exact DRAT Refutations, and $2^{n-2}$ Integer Realizations

Independent formalization, AST-pure zero-float exact-$\mathbb{Z}/\mathbb{Q}$ verification suite, DRAT proof replay, and geometric constructions synthesizing key algebraic-combinatorial reductions in **`Erdos107.erdos_107`** (the Happy Ending Problem: $f(n) = 2^{n-2} + 1$).

## Core Contributions
1. **Constructive `Init`-Only Lean 4.36.0 (`lean/Erdos107Packets.lean`)**:
   - **Zero `sorry`, zero `Classical.choice`, zero `Mathlib`, `-DwarningAsError=true`.**
   - Proves the exact 4-point Plücker determinant syzygy (`det2_plucker`) and both $x$-gap monotonicity identities (`gap_monotone_id1`, `gap_monotone_id2`) over $\mathbb{Z}^2$.
   - Establishes `geom_realization_satisfies_packet4`: every strictly $x$-monotone general-position planar set realizes a rank-3 monotone Boolean signotope (`packet4`, 8/16 valid patterns, 4 convex / 4 interior-triangle patterns).
   - Proves the constructive binomial & Erdős–Szekeres Cup-Cap recurrence (`esBound_recurrence`, `binom_row_sum_eq_pow2`, `es_lower_le_upper`, `esBound_strict_gap_ge4`).
   - Evaluates kernel-verified finite witnesses (`[]` zero axioms for `geom_n4_exact_witness`, `geom_n8_exact_witness`, `geom_n16_exact_witness`, verifying all 560 triple determinants and 8,008 6-subsets of $N=16$, plus exhaustive 1,024-state `signotope_n5_no_convex4_free_unsat`).
2. **AST-Pure Zero-Float Verifier (`scripts/verify_erdos107.py`)**:
   - Strictly `ast.Div`-free, zero `float` literals, zero banned numeric imports (`math`/`numpy`/`scipy`/`mpmath`).
   - Emits 16 SHA-256 certificates (`certificates/C01..C16` + `certificates/MANIFEST.json`):
     - Exact signotope census matching OEIS `A006245` for $N=3..7$ (`2, 8, 62, 908, 24698`).
     - Pure-integer independent DRAT replay (`0` RAT steps, derived `[]`) confirming $f_{\mathrm{sig}}(4)=5$ (`24` RUP steps) and $f_{\mathrm{sig}}(5)=9$ (`2,713` RUP steps).
     - Explicit parabolic-cascade $\mathbb{Z}^2$ constructions of exact size $2^{n-2}$ ($N=2, 4, 8, 16, 32$) verified convex-$n$-gon-free via both exhaustive $k$-subset scan and cross-validated $O(N^3)$ Cup-Cap DP.
     - Exact Harborth empty vs. general convex polygon decomposition (`C11`) and $SL_2(\mathbb{Z})$ unimodular shear stress tests (`C16`).
3. **Adversarial Suite & Publication Monograph**:
   - `tests/test_adversarial.py`: 60 automated tests enforcing AST purity, Lean constructive hygiene, byte-exact SHA-256 manifest integrity, and combinatorial invariants.
   - `paper/main.tex` & `paper/main.pdf`: Full monograph with 3 300-DPI figures (`figures/`).

## Reproduction (OVH Compute / Native Linux)
```bash
lake build
python3 scripts/verify_erdos107.py
pytest -q tests/test_adversarial.py
python3 scripts/generate_figures.py
(cd paper && pdflatex main.tex && pdflatex main.tex)
```
