# Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# YMZeroSlotOPE: Finite-Rank OPE Jet Obstruction for Zero-Field-Only Violations in the Public Yang-Mills Specification

**Author:** Jarett Dunn (`@staccoverflow`)

Standalone zero-Mathlib Lean `4.37.1` formalization (`YMZeroSlotOPE.lean`, zero imports, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors, zero warnings) plus exact analytic-derivative numerical check (`check_ohta_analytic_rank.py`) addressing the **zero-field-only** half of the open question posed by Shigemi Ohta (`arXiv:2612.40437v1`, 24 December 2026) regarding the public Lean 4 specification of the existence half of four-dimensional Yang-Mills theory (`github.com/yang-mills-group/YM`, `ChallengeSpec.lean`).

## Problem and Honest Scope

Ohta (`arXiv:2612.40437v1`, Section 7) proved that boundary-value uniqueness (`BU`) holds for `n = 1` insertion and fails for `n >= 2` via a Bochner-integral counterexample `F(z, xi) = Phi(z_2 - z_1, xi_1)` whose imaginary-time values are smooth, leaving open whether the full set of public clauses (including `OperatorProductExpansion`) forces zero slots (`C_{chi_*}(a; x) = 0` when a slot carries a zero field).

We prove the exact algebraic obstruction for **zero-field-only** violations: suppose a hierarchy satisfies `ChallengeSpec.lean`'s `OperatorProductExpansion`, `Reconstructed.smooth`, and `Reconstructed.permutation`, and no nonzero actor couples to `(4, 0)` at the selected character (`C_{chi_*}((j, actor j i), (4, 0); x, y) = 0` whenever `actor j i != 0`). Then for every `m >= 0`, every `o`, and every finite set of spectator points `y_1, ..., y_N != o`, the degree-`<= m` jet matrix `J_{l, alpha} = partial_x^alpha K_4(o, y_l)` of `K_4(x, y) = C_{chi_*}((4, 0), (4, 0); x, y)` lies in the span of the `m + 5` zero-channel vectors `{K_j(o, .) : 0 <= j <= m + 4}`, so `rank(J_m) <= m + 5` regardless of how wild or discontinuous the OPE coefficients `c_j(x, o)` are.

- **Exact 4D dimension deficit (`ope_dim_4d_strict_gt`):** `m + 5 < C(m + 4, 4)` for all `m >= 2` (`m = 2: 7 < 15`; `m = 3: 8 < 35`; `m = 4: 9 < 70`; `m = 5: 10 < 126`).
- **Exact 2D dimension deficit (`ope_dim_2d_strict_gt`):** `m + 5 < C(m + 2, 2)` for all `m >= 3` (`m = 3: 8 < 10`; `m = 4: 9 < 15`; `m = 5: 10 < 21`).
- **Single-channel (`d = 1`) separability (`single_channel_separable_jet`):** if only `K_4` is nonzero, every jet obeys `w_2 a = w_1 b`, refuting convex shift kernels (`difference_kernel_nonseparable_witness`).
- **Numerical check on Ohta's exact kernel (`check_ohta_analytic_rank.py`):** for `G_0(tau, s) = exp(-u D_0(tau))` with `u = 1 / |s - p_0|^2`, `x_0 = 0.7`, `eps = 0.35`, the exact recursive power-series 2D jet has rank `6 <= 7` at `m = 2`, **`10 > 8`** at `m = 3` (`sv_min/sv_max = 6.801e-8`), **`13 > 9`** at `m = 4`, and **`14 > 10`** at `m = 5`, ruling out zero-field-only grafting onto `ChallengeSpec.lean`.

**What remains open (honest scope):** This does **not** prove `Properties => SelectedZeroSlot` in full generality. In `ChallengeSpec.lean`, `T.Channel j` can carry `O(j^3)` linearly independent nonzero actors (`actor j i != 0`); an adversary could still attempt to propagate zero-slot violations onto infinitely many nonzero actors (or build a low-rank `rank(J_m) <= m + 5` non-integrable continuation). Note also that `YMZeroSlotOPE.lean` formalizes the exact `Nat`/`Int` algebraic core (`binom`, jet-vanishing under scaled remainder bounds, orthogonal projection, dimension inequalities, and `d = 1` separability witness), not the analytic `ContDiffOn` Taylor theorem linking `ChallengeSpec.lean` directly to the integer jet model.

## Lean 4 Verification and Axioms

Verified with Lean `4.37.1` (`lean -DautoImplicit=false YMZeroSlotOPE.lean`): `RC=0`, `0` errors, `0` warnings, `0` imports, `0` `set_option`.

All `18/18` declarations in namespace `YMZeroSlotOPE` use only subsets of `[propext, Classical.choice, Quot.sound]`. Of the 12 theorems printed by `#print axioms` at the bottom of `YMZeroSlotOPE.lean`:
- **Zero axioms (3/12):** `jetDim2_le_jetDim4`, `ope_dim_4d_gap_table`, `difference_kernel_nonseparable_witness`.
- **Standard 3 axioms `[propext, Classical.choice, Quot.sound]` (9/12):** `two_mul_binom2`, `ope_dim_2d_strict_gt`, `ope_dim_4d_strict_gt`, `polyEval_natAbs_le`, `head_eq_zero_of_scaled_bound`, `all_coeffs_zero_of_scaled_bound`, `dot_linComb_eq_zero`, `ope_jet_in_channel_span`, `single_channel_separable_jet`.

## Reproduce

```bash
lean -DautoImplicit=false YMZeroSlotOPE.lean
python3 check_ohta_analytic_rank.py
shasum -a 256 -c SHA256SUMS.txt
```

## Prior Art and Credits

- Shigemi Ohta, *"Boundary-value clauses, integrability conventions, and the finite-mass condition in a formal statement of four-dimensional Yang-Mills theory"*, `arXiv:2612.40437v1` (24 December 2026).
- Yang-Mills Working Group (M. R. Douglas, D. J. Gross, A. Jaffe, I. R. Klebanov, N. Nekrasov), `github.com/yang-mills-group/YM` (`ChallengeSpec.lean`, commit `319ecd52`).

## AI Disclosure

This formalization, companion verification script, and README were drafted and checked with AI assistance under the author's direction. Every Lean theorem was checked by the Lean `4.37.1` kernel with zero imports, zero `sorry`, and zero `native_decide`.
