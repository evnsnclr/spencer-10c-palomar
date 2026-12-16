module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Spencer.Linear.Upper2698642

/-!
# An upper bound for the Spencer discrepancy constant

The theorem is the square case of `Spencer.Linear.balance2698642`.
This file does not import Challenge.
-/

@[expose] public section

namespace Spencer10c

/-- Every real square matrix with entries in `[-1, 1]` has a signing whose
row sums are at most `(1349321/500000) √n` in absolute value. -/
theorem upper_bound_1349321_div_500000 (n : ℕ) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j : Fin n, |A i j| ≤ 1) :
    ∃ x : Fin n → ℝ, (∀ j : Fin n, x j = 1 ∨ x j = -1) ∧
      ∀ i : Fin n, |∑ j : Fin n, A i j * x j| ≤ (1349321 : ℝ) / 500000 * Real.sqrt n :=
  Spencer.Linear.balance2698642 (Matrix.of A) hA

end Spencer10c
