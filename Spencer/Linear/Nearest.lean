module

public import Spencer.Global.R295.Frame
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Direct rounding when the fractional point has little resource -/
open Finset
noncomputable section
namespace Spencer.Global.R295

variable {n : ℕ} (R : Profile)

theorem distance_charge (x : ℝ) (hx : |x| ≤ 1) : 0.275 * (1 - |x|) ≤ R.ρ x := by
  have hsq : x^2 ≤ |x| := by nlinarith [sq_abs x, abs_nonneg x]
  refine le_trans ?_ (R.lower x hx)
  calc
    _ ≤ 0.275 * (1 - x^2) := by linarith
    _ ≤ _ := by
      rw [mul_comm (0.275:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem nearest (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, |A i j| ≤ 1)
    (u : Fin n → ℝ) (hu : u ∈ cube n) (hn : 11 ≤ n)
    (hs : R.value u ≤ 0.65 / (n:ℝ)) :
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ i, |∑ j, A i j * (ε j - u j)| ≤ 6 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold Profile.value at hs
  have hh := (div_le_div_iff_of_pos_right hp).mp hs
  let ε (j : Fin n) := if 0 ≤ u j then (1:ℝ) else -1
  have he (j : Fin n) : |ε j - u j| = 1 - |u j| := by
    have hj := abs_le.mp (hu j)
    unfold ε
    split
    · next h => rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ 1 - u j)]
    · next h => rw [abs_of_neg (not_le.mp h), abs_of_nonpos (by linarith : -1-u j ≤ 0)]; ring
  refine ⟨ε, fun j => ?_, fun i => ?_⟩
  · unfold ε
    split <;> simp
  · apply le_trans (abs_sum_le_sum_abs _ _)
    have hx : 0.275 * (∑ j, |A i j * (ε j - u j)|) ≤ ∑ j, R.ρ (u j) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,he]
      refine le_trans ?_ (distance_charge R (u j) (hu j))
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (sub_nonneg.mpr (hu j)) (ha i j)) (by norm_num)
    linarith

end Spencer.Global.R295
