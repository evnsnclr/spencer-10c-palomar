module

public import Spencer.Linear.Small

@[expose] public section

/-! # Fractional signs at orders covered by the fourth moment -/
open Finset
noncomputable section
namespace Spencer.Linear

theorem fourthBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, |A i j| ≤ 1)
    (z : Fin n → ℝ) (hz : ∀ j, |z j| ≤ 1) {C : ℝ} (hc : 0 ≤ C)
    (hk : 3*(n:ℝ)+1 ≤ C^4) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * (ε j - z j)| ≤ C * Real.sqrt n := by
  obtain ⟨ε,hε,h⟩ := Small.fourth A ha z hz
  refine ⟨ε,hε,?_⟩
  intro i
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity : 0 ≤ C * Real.sqrt n)
  calc
    _ = (∑ j, A i j * (ε j - z j))^4 := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]
    _ ≤ ∑ k, (∑ j, A k j * (ε j - z j))^4 := single_le_sum
        (f := fun k => (∑ j, A k j * (ε j - z j))^4) (fun _ _ => by positivity) (mem_univ i)
    _ ≤ (n:ℝ) * (3*n^2+n) := h
    _ = (3*(n:ℝ)+1) * n^2 := by ring
    _ ≤ C^4 * n^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, show (4:ℕ) = 2*2 by decide, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]

end Spencer.Linear
