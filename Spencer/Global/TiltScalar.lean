module

public import Spencer.Global.TiltProofs
public import Spencer.Global.TiltCoordinate

@[expose] public section

/-! The radius-0.295 rounding rule satisfies all scalar hypotheses,
including the six tilted intervals and the unshifted tail. -/
noncomputable section
open Set
namespace Spencer.Global.Tilt
open Spencer.Global.Bent (N E log_ratio)
open Check295

private theorem alphaLo_le : rule295.alphaLo ≤ rule295.alpha := by
  apply Real.le_sqrt_of_sq_le
  norm_num [rule295]

private theorem alpha_le_hi : rule295.alpha ≤ rule295.alphaHi := by
  apply (Real.sqrt_le_iff).mpr
  norm_num [rule295]

private theorem a_exp : rule295.a ≤ Real.exp (-rule295.L) := by
  have ha : 0 < rule295.a := by norm_num [rule295]
  have h : rule295.L ≤ Real.log (1/rule295.a) :=
    le_trans (by norm_num [N,E,rule295]) (log_ratio ha (by norm_num [rule295]))
  rw [one_div, Real.log_inv] at h
  rw [← Real.log_le_iff_le_exp ha]
  linarith only [h]

private theorem wt_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 < rule295.wt x true := by
  obtain ⟨_,hk,_,hq,_,_⟩ := signs hx
  have hz : 0 ≤ z x := sub_nonneg.mpr hx.2
  apply hq.trans_le
  rw [← sub_nonneg, Rule.wt_q]
  exact mul_nonneg hz (sub_nonneg.mpr hk.le)

private theorem wt_lower {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (b : Bool) :
    rule295.prob x b * Real.exp (rule295.gain x b) ≤ rule295.wt x b := by
  obtain ⟨hl,_,hv,hq,_,_⟩ := signs hx
  apply le_of_eq
  cases b
  · change z x * rule295.ell x * Real.exp (Real.log (rule295.V x / rule295.ell x)) =
      z x * rule295.V x
    rw [Real.exp_log (div_pos (hl.trans hv) hl)]
    field_simp
  · change rule295.q x * Real.exp (Real.log (rule295.wt x true / rule295.q x)) =
      rule295.wt x true
    rw [Real.exp_log (div_pos (wt_pos hx) hq)]
    field_simp

private theorem wt_nonneg_295 : ∀ x ∈ Icc (0:ℝ) 1, ∀ b, 0 ≤ rule295.wt x b := by
  intro x hx b
  obtain ⟨hl,_,hv,_,_,_⟩ := signs hx
  cases b
  · exact mul_nonneg (sub_nonneg.mpr hx.2) (hl.trans hv).le
  · exact (wt_pos hx).le

private theorem shift_pos {l t T : ℝ}
    (hs : 0 < rule295.kappa l-T) (hsq : 2*rule295.lam ≤ (rule295.kappa l-T)^2)
    (ht : l ≤ t) :
    0 < rule295.kappa t-T ∧ 2*rule295.lam ≤ (rule295.kappa t-T)^2 := by
  have hi : rule295.kappa l-T ≤ rule295.kappa t-T := by
    unfold Rule.kappa
    norm_num [rule295]
    linarith
  exact ⟨hs.trans_le hi,hsq.trans (pow_le_pow_left₀ hs.le hi _)⟩

set_option maxHeartbeats 3500000 in
theorem scalar295 : Scalar rule295 where
  r_pos := by norm_num [rule295]
  r_lt := by norm_num [rule295]
  gamma_pos := by norm_num [rule295]
  delta_pos := by norm_num [rule295]
  delta_lt := by norm_num [rule295]
  a_pos := by norm_num [rule295]
  a_lt := by norm_num [rule295]
  R_pos := by norm_num [Rule.R,rule295]
  A_pos := by norm_num [rule295]
  alpha_pos := lt_of_lt_of_le (by norm_num [rule295]) alphaLo_le
  lam_pos := by norm_num [Rule.lam,rule295]
  t₀_pos := by norm_num [rule295]
  tc_gt := by norm_num [rule295]
  W_zero := by norm_num [rule295]
  alphaLo_pos := by norm_num [rule295]
  alphaLo_le := alphaLo_le
  kappa_pos := by norm_num [Rule.kappa,rule295]
  kappa_sq := by norm_num [Rule.kappa,Rule.lam,rule295]
  D_add_L := by norm_num [rule295]
  a_exp := a_exp
  budget_nonneg := by
    intro x hx
    rw [Rule.budget_eq]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (signs hx).2.2.2.2.1.le
  wt_nonneg := fun {_} hx => wt_nonneg_295 _ hx
  prob_nonneg := by
    intro x hx b
    obtain ⟨hl,_,_,hq,_,_⟩ := signs hx
    cases b
    · exact mul_nonneg (sub_nonneg.mpr hx.2) hl.le
    · exact hq.le
  prob_sum := by
    intro x
    rw [Fintype.sum_bool]
    simp [Rule.prob,Rule.q]
  wt_lower := wt_lower
  coordinate := by
    intro x hx
    obtain ⟨hl,hk,hv,hq,hh,_⟩ := signs hx
    exact rule295.coordinate_of_residual hx hl hk.le hv.le hq hh
      (by norm_num [Rule.R,rule295]) (by norm_num [Rule.lam,rule295])
      (mul_le_mul_of_nonpos_left alpha_le_hi (by norm_num [rule295])) (residual_pos hx).le
  tilted := by
    intro t ht
    have h0 : (1533/1000) ≤ t := by norm_num [rule295] at ht; exact ht
    rcases le_total t (47281/25000) with hu | h1
    · have hs := shift_pos (T := (29697/100000)) (by norm_num [Rule.kappa,rule295])
        (by norm_num [Rule.lam,Rule.kappa,rule295]) h0
      refine ⟨(29697/100000),by norm_num,hs.1,hs.2,?_,
        rule295.panel_mid wt_nonneg_295 panel00 panel01 ⟨h0,hu⟩⟩
      norm_num [rule295]
      linarith only [hu]
    rcases le_total t (205523/100000) with hu | h2
    · have hs := shift_pos (T := (7899/50000)) (by norm_num [Rule.kappa,rule295])
        (by norm_num [Rule.lam,Rule.kappa,rule295]) h1
      refine ⟨(7899/50000),by norm_num,hs.1,hs.2,?_,
        rule295.panel_mid wt_nonneg_295 panel11 panel12 ⟨h1,hu⟩⟩
      norm_num [rule295]
      linarith only [hu]
    rcases le_total t (216103/100000) with hu | h3
    · have hs := shift_pos (T := (12187/100000)) (by norm_num [Rule.kappa,rule295])
        (by norm_num [Rule.lam,Rule.kappa,rule295]) h2
      refine ⟨(12187/100000),by norm_num,hs.1,hs.2,?_,
        rule295.panel_mid wt_nonneg_295 panel22 panel23 ⟨h2,hu⟩⟩
      norm_num [rule295]
      linarith only [hu]
    rcases le_total t (112963/50000) with hu | h4
    · have hs := shift_pos (T := (2519/25000)) (by norm_num [Rule.kappa,rule295])
        (by norm_num [Rule.lam,Rule.kappa,rule295]) h3
      refine ⟨(2519/25000),by norm_num,hs.1,hs.2,?_,
        rule295.panel_mid wt_nonneg_295 panel33 panel34 ⟨h3,hu⟩⟩
      norm_num [rule295]
      linarith only [hu]
    rcases le_total t (238601/100000) with hu | h5
    · have hs := shift_pos (T := (33/400)) (by norm_num [Rule.kappa,rule295])
        (by norm_num [Rule.lam,Rule.kappa,rule295]) h4
      refine ⟨(33/400),by norm_num,hs.1,hs.2,?_,
        rule295.panel_mid wt_nonneg_295 panel44 panel45 ⟨h4,hu⟩⟩
      norm_num [rule295]
      linarith only [hu]
    rcases le_total t (261949/100000) with hu | h6
    · have hs := shift_pos (T := (5773/100000)) (by norm_num [Rule.kappa,rule295])
        (by norm_num [Rule.lam,Rule.kappa,rule295]) h5
      refine ⟨(5773/100000),by norm_num,hs.1,hs.2,?_,
        rule295.panel_mid wt_nonneg_295 panel55 panel56 ⟨h5,hu⟩⟩
      norm_num [rule295]
      linarith only [hu]
    have hs := shift_pos (T := 0) (by norm_num [Rule.kappa,rule295])
      (by norm_num [Rule.lam,Rule.kappa,rule295]) h6
    refine ⟨0,le_rfl,hs.1,hs.2,by norm_num [rule295],?_⟩
    apply rule295.panel_tail wt_nonneg_295 (by norm_num [rule295]) (by norm_num [rule295]) _ h6
    simpa using panel66

end Spencer.Global.Tilt
