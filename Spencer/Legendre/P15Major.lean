module

public import Spencer.Legendre.P15Shape
public import Spencer.Legendre.Compact

@[expose] public section

/-! # Majorant on the two parts of the compact interval -/

namespace Spencer.Legendre.P15
open Set Finset Global.Bivar Global.Tilt

lemma tDen_pos : 0 < (tDen:ℝ) := by
  have he : 0 < (expDen:ℝ) := by norm_num [expDen]
  have hf : 0 < (Nat.factorial 18:ℝ) := by exact_mod_cast Nat.factorial_pos 18
  rw [tDen,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  exact mul_pos hf (pow_pos he _)

lemma eval_expNum (t : ℝ) : ueval expNum (pc t) / expDen = rule295.Q t := by
  norm_num [ueval,expNum,pc,a,b,expDen,Rule.Q,rule295]
  ring

private theorem major_of_positive {w : U} {d : ℤ} {t y : ℝ}
    (hd : 0 < (d:ℝ)) (hw : ueval w (pc t) = d*y)
    (hpos : 0 < ueval (majorNum w d) (pc t)) (ht : 1.533 ≤ t) :
    Real.exp (-rule295.Q t) ≤ y := by
  have hy : 0 ≤ rule295.Q t := by
    norm_num [Rule.Q,rule295]
    nlinarith only [sq_nonneg (t-1.533),ht]
  have hsum : ueval (taylor expNum expDen 18) (pc t) =
      tDen * (∑ i ∈ range 19, (rule295.Q t)^i / (i.factorial:ℝ)) := by
    rw [eval_taylor _ _ (by norm_num [expDen]),eval_expNum,tDen,Int.cast_mul,
      Int.cast_natCast,Int.cast_pow]
  rw [majorNum,ueval_sub,ueval_mul,hsum,hw,ueval,ueval,Int.cast_mul] at hpos
  have htaylor : 1 < y * ∑ i ∈ range 19, (rule295.Q t)^i / (i.factorial:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (mul_nonneg hd.le tDen_pos.le)
    linarith only [hpos]
  have hn : 0 ≤ ∑ i ∈ range 19, (rule295.Q t)^i / (i.factorial:ℝ) :=
    sum_nonneg fun _ _ => by positivity
  have hp : 0 ≤ y := by
    by_contra! hn'
    linarith only [htaylor,mul_nonpos_of_nonpos_of_nonneg hn'.le hn]
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact htaylor.le.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hy 19) hp)

theorem major (t : ℝ) (ht : t ∈ Icc 1.533 b) :
    Real.exp (-rule295.Q t) ≤ (raw.truncate l).Y 0 t := by
  rcases le_total t l with hl|hl
  · rw [left_eq hl]
    exact major_of_positive uDen_pos (eval_yNum t) (majorLeft_cert t ⟨ht.1,hl⟩) ht.1
  · rw [right_eq hl]
    have hp : ueval pnum (pc t) = pDen * p t := by
      rw [p,show (pDen:ℝ) = PD by norm_num [PD,pDen]]
      exact (mul_div_cancel₀ _ (by norm_num [PD])).symm
    exact major_of_positive (by norm_num [pDen]) hp (majorRight_cert t ⟨hl,ht.2⟩) ht.1

end Spencer.Legendre.P15
