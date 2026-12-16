module

public import Spencer.Closing.Rank
public import Spencer.Legendre.Mass

@[expose] public section

/-! # Summing the two price inequalities -/
open Finset Module
noncomputable section
namespace Spencer.Legendre


variable {ι : Type*} [Fintype ι] [Nonempty ι]
namespace Barrier
variable (m : Barrier) {t : ι → ℝ}

theorem cap_lt {u D δ η μ : ℝ} (ht : ∀ i, m.a ≤ t i) (hz : m.score t < u)
    (hd : d*(1+u) ≤ D-u)
    (hδ : 0 < δ) (hξ : (∑ i, m.toBase.S (m.avg t) (t i)) = δ*(D-u))
    (hη : 0 ≤ η) (hp : ∀ i, m.toBase.priced m.a (m.avg t) δ η μ (t i)) :
    (∑ i, m.toBase.T m.a (m.avg t) δ (t i)) < (D-d*η)*δ := by
  have he := sum_le_sum (s := univ) fun i _ => (hp i).1
  simp only [sum_add_distrib,← mul_sum,hξ,m.sum_B ht,mul_zero,add_zero] at he
  have dd : 0 < d := by norm_num [d]
  have hp' : 0 < (1+d*η)*δ :=
    mul_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg dd.le hη)) hδ
  refine lt_of_le_of_lt he ?_
  change (1-η)*(δ*(D-u)) + (1+d*η)*δ*m.score t < _
  linarith only [mul_lt_mul_of_pos_left hz hp',
    mul_le_mul_of_nonneg_left hd (mul_nonneg hη hδ.le)]

omit [Nonempty ι] in
theorem cap_eq [DecidableEq ι] (t : ι → ℝ) (δ : ℝ) (F : Finset ι)
    (hf : ∀ i, i ∈ F ↔ t i = m.a ∨ δ ≤ m.toBase.ddY (m.avg t) (t i)) :
    (∑ i, m.toBase.T m.a (m.avg t) δ (t i)) =
      F.card*δ + ∑ i, if i ∈ F then 0 else m.toBase.ddY (m.avg t) (t i) := by
  have he (i : ι) : m.toBase.T m.a (m.avg t) δ (t i) =
      (if i ∈ F then δ else 0) + (if i ∈ F then 0 else m.toBase.ddY (m.avg t) (t i)) := by
    by_cases hi : i ∈ F
    · rcases (hf i).mp hi with ht|hw
      · simp [Base.T,hi,ht]
      · simp [Base.T,hi,min_eq_left hw]
    · have h := not_or.mp (mt (hf i).mpr hi)
      simp [Base.T,hi,h.1,min_eq_right (not_le.mp h.2).le]
  simp only [he,sum_add_distrib]
  simp

end Barrier
end Spencer.Legendre
