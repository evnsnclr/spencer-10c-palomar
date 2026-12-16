module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# An upper bound for the Spencer discrepancy constant

Constant 10c of the optimization constants collection is the least real `K`
such that every real `n × n` matrix with entries in `[-1, 1]` has a signing
`x ∈ {-1, 1}ⁿ` with `‖A x‖_∞ ≤ K √n`, for every order `n`.

The statement below says that `K = 1349321/500000 = 2.698642` is admissible.
It uses only Mathlib notions. A matrix is a function `Fin n → Fin n → ℝ`,
the entry condition is `|A i j| ≤ 1`, a signing takes the values `1` and `-1`,
and the bound is imposed on every row. The order `n = 0` is included and
is vacuous. The hypotheses and conclusion are written as in the last
conjunct of the registered statement `C10c.c10c_spencer_upper_bound`
of PALOMAR-2026-12-12-000035, with a smaller constant.
-/

@[expose] public section

namespace Spencer10c

/-- Every real square matrix with entries in `[-1, 1]` has a signing whose
row sums are at most `(1349321/500000) √n` in absolute value. -/
theorem upper_bound_1349321_div_500000 (n : ℕ) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j : Fin n, |A i j| ≤ 1) :
    ∃ x : Fin n → ℝ, (∀ j : Fin n, x j = 1 ∨ x j = -1) ∧
      ∀ i : Fin n, |∑ j : Fin n, A i j * x j| ≤ (1349321 : ℝ) / 500000 * Real.sqrt n := by
  sorry

end Spencer10c
