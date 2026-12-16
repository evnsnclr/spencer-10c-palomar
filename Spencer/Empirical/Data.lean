module

public import Spencer.Global.MovingData

@[expose] public section

/-! # Scalar hypotheses for an empirical row moment -/

open Set
noncomputable section
namespace Spencer.Empirical

def progress (lo r v : ℝ) : ℝ := (v-lo)/(r-lo)

def extra (lo r v e : ℝ) : ℝ := progress lo r v * e^2 / 2

def curv (lo r : ℝ) (hz hzz gz gzz : ℝ → ℝ → ℝ) (v e z : ℝ) : ℝ :=
  hz v z + 2*z*hzz v z + progress lo r v * e * (gz v z + 2*z*gzz v z)

def drift (lo r : ℝ) (L Lp : ℝ → ℝ) (hv hz gv gz : ℝ → ℝ → ℝ)
    (v e z : ℝ) : ℝ :=
  L v*hv v z - Lp v*z*hz v z - L v +
    progress lo r v * e * (L v*gv v z - Lp v*z*gz v z) + L v*e^2/(2*(r-lo))

def surplus (lo r : ℝ) (L Lp : ℝ → ℝ) (h hv hz g gv gz : ℝ → ℝ → ℝ)
    (v e z t c ℓ μ q : ℝ) : ℝ :=
  drift lo r L Lp hv hz gv gz v e z + v*t - c +
    ℓ*(h v z + extra lo r v e - v) + μ*(g v z - e) + q*(v*t/r - c)

structure Bounds (lo r : ℝ) (L Lp cap : ℝ → ℝ)
    (h hv hz hzz g gv gz gzz : ℝ → ℝ → ℝ) : Prop where
  L_pos : 0 < L r
  Lp_neg : ∀ v ∈ Icc lo r, Lp v < 0
  h_zero : ∀ v ∈ Icc lo r, h v 0 = 0
  g_zero : ∀ v ∈ Icc lo r, g v 0 = 0
  hz_pos : ∀ v ∈ Icc lo r, ∀ z ∈ Icc (0:ℝ) 1, 0 < hz v z
  fixed : ∀ v ∈ Icc lo r, 0.824 ≤ h v 1
  lower_g : ∀ v ∈ Icc lo r, ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ v*g v z + h v z/5
  upper_g : ∀ v ∈ Icc lo r, ∀ z ∈ Icc (0:ℝ) 1, g v z ≤ cap v
  cap_le : ∀ v ∈ Icc lo r, cap v ≤ 0.8
  W_pos : ∀ v ∈ Icc lo r, ∀ e ∈ Icc (-0.2:ℝ) (cap v),
    ∀ z ∈ Icc (0:ℝ) 1, 0 < curv lo r hz hzz gz gzz v e z
  prices : ∀ v ∈ Icc lo r, ∀ e ∈ Icc (-0.2:ℝ) 0.8, ∀ ξ ∈ Icc (0:ℝ) 1,
    ∃ ℓ μ q : ℝ, 0 ≤ q ∧ (0.149 < v → q ≤ 0.1) ∧ (ξ = 1 → 0.099 ≤ q) ∧
    ∀ z ∈ Icc (0:ℝ) 1,
      let t := curv lo r hz hzz gz gzz v e ξ
      let W := curv lo r hz hzz gz gzz v e z
      (z ≤ ξ → 0 < surplus lo r L Lp h hv hz g gv gz v e z t W ℓ μ q) ∧
      (ξ ≤ z → 0 < surplus lo r L Lp h hv hz g gv gz v e z t t ℓ μ q)

end Spencer.Empirical
