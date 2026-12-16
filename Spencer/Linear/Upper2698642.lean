module

public import Spencer.Legendre.P15Certified
public import Spencer.Empirical.A2698642Main
public import Spencer.Empirical.A269956Prices

@[expose] public section

/-! # Empirical sign and binary rounding in arbitrary width -/
noncomputable section
namespace Spencer.Linear

theorem square2698642 (n : ℕ) : Bound n n ((1349321/500000)*Real.sqrt n) :=
  Empirical.A2698642.square_of_prices Empirical.A269956.prices Legendre.P15.compact n

variable {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (ha : ∀ i j, |A i j| ≤ 1)
include ha

theorem sign2698642 (z : Fin m → ℝ) (hz : ∀ j, |z j| ≤ 1) :
    ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * (ε j - z j)| ≤ (1349321/500000 : ℝ) * Real.sqrt n :=
  extend (square2698642 n) A ha z hz

theorem balance2698642 :
    ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * ε j| ≤ (1349321/500000 : ℝ) * Real.sqrt n :=
  zero_target (square2698642 n) A ha

theorem binary1349321 (u : Fin m → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1) :
    ∃ b : Fin m → ℝ, (∀ j, b j = 0 ∨ b j = 1) ∧
      ∀ i, |∑ j, A i j * (b j - u j)| ≤ (1349321/1000000 : ℝ) * Real.sqrt n := by
  rw [show (1349321/1000000 : ℝ) * Real.sqrt n = (1349321/500000) * Real.sqrt n / 2 by ring]
  exact binary (square2698642 n) A ha u hu

end Spencer.Linear
