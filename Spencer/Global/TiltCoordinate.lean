module

public import Spencer.Global.TiltResidual

@[expose] public section

/-! Derive the pointwise quadratic inequality from the entropy residual.
The displacement parameter S is arbitrary. The endpoint x = 1 produces
zero weight on the minus sign and is covered without dividing by 1-x. -/
noncomputable section
open Set
namespace Spencer.Global.Tilt
open Spencer.Global.Bent (Poly N E E_pos log_ratio)
namespace Rule

variable (P : Rule)

theorem wt_q (x : ℝ) : P.wt x true - P.q x = z x * (P.ell x - P.k x) := by
  simp only [wt,q,p,if_true]
  ring

theorem budget_eq (x : ℝ) : P.budget x = z x*P.diag x := by
  unfold budget z diag
  ring

theorem gain_lower {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hl : 0 < P.ell x) (hk : P.k x ≤ P.ell x) (hv : P.ell x ≤ P.V x)
    (hq : 0 < P.q x) :
    z x*P.gainNum x ≤ P.gainMean x * P.gainDen x := by
  have hz : 0 ≤ z x := sub_nonneg.mpr hx.2
  have hw : P.q x ≤ P.wt x true :=
    sub_nonneg.mp ((P.wt_q x).symm ▸ mul_nonneg hz (sub_nonneg.mpr hk) :
      0 ≤ P.wt x true-P.q x)
  have h1 := E_pos (hq.trans_le hw) hq
  have h2 := E_pos (hl.trans_le hv) hl
  have hp := (div_le_iff₀ h1).mp (log_ratio hq hw)
  have hm := (div_le_iff₀ h2).mp (log_ratio hl hv)
  rw [P.wt_q] at hp
  have hpp := mul_le_mul_of_nonneg_left hp (mul_nonneg hq.le h2.le)
  have hmm := mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hz hl.le) h1.le)
  simp only [gainNum,gainMean,gainDen,gain,p,if_true,Bool.false_eq_true,if_false]
  linear_combination hpp + hmm

set_option maxHeartbeats 1600000 in
theorem coordinate_of_residual {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hl : 0 < P.ell x) (hk : P.k x ≤ P.ell x) (hv : P.ell x ≤ P.V x)
    (hq : 0 < P.q x) (hh : 0 < P.diag x) (hR : 0 < P.R) (hlam : 0 < P.lam)
    (hmu : P.B*P.alphaHi ≤ P.mu) (hr : 0 ≤ P.residual x) (S : ℝ) :
    P.lam * (2*S*P.mean x - S^2*P.budget x/P.R + P.variance x) -
      P.mu*P.mean x - P.gainMean x ≤ (P.D+P.L)*P.budget x/P.R := by
  have hz : 0 ≤ z x := sub_nonneg.mpr hx.2
  have hw : P.q x ≤ P.wt x true := by
    rw [← sub_nonneg,P.wt_q]; exact mul_nonneg hz (sub_nonneg.mpr hk)
  have he : 0 < P.gainDen x :=
    mul_pos (E_pos (hq.trans_le hw) hq) (E_pos (hl.trans_le hv) hl)
  have hgm := sub_nonneg.mpr (P.gain_lower hx hl hk hv hq)
  have hmean : 0 ≤ P.mean x := by
    have hx0 := hx.1
    unfold mean d
    positivity
  have hmm := sub_nonneg.mpr hmu
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < P.R*P.diag x*P.gainDen x)
  have h : ((P.D+P.L)*P.budget x/P.R -
      (P.lam * (2*S*P.mean x - S^2*P.budget x/P.R + P.variance x) -
      P.mu*P.mean x - P.gainMean x)) * (P.R*P.diag x*P.gainDen x) =
      z x * (P.residual x + P.lam*(S*P.diag x-P.R*P.d x)^2*P.gainDen x) +
      P.R * P.diag x * (P.gainMean x * P.gainDen x - z x*P.gainNum x) +
      P.R * P.diag x * P.gainDen x * (P.mu-P.B*P.alphaHi)*P.mean x := by
    rw [budget_eq]
    unfold residual mean variance p
    field_simp
    ring
  rw [h]
  positivity

end Rule
end Spencer.Global.Tilt
