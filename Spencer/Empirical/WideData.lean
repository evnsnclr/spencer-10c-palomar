module

public import Spencer.Empirical.Data

@[expose] public section

/-! # Three empirical row moments and centered curvature bounds -/

open Set
noncomputable section
namespace Spencer.Empirical.Wide

def extra (lo r v f e m : ℝ) : ℝ := progress lo r v * (f^2+e^2+m^2) / 2

def grad (lo r : ℝ) (hz gz jz pz : ℝ → ℝ → ℝ) (v f e m z : ℝ) : ℝ :=
  hz v z + progress lo r v * (f*gz v z + e*jz v z + m*pz v z)

def curv (lo r : ℝ) (hz hzz gz gzz jz jzz pz pzz : ℝ → ℝ → ℝ) (v f e m z : ℝ) : ℝ :=
  hz v z + 2*z*hzz v z + progress lo r v *
    (f*(gz v z + 2*z*gzz v z) + e*(jz v z + 2*z*jzz v z) + m*(pz v z + 2*z*pzz v z))

def drift (lo r : ℝ) (L Lp : ℝ → ℝ) (hv hz gv gz jv jz pv pz : ℝ → ℝ → ℝ)
    (v f e m z : ℝ) : ℝ :=
  L v*hv v z - Lp v*z*hz v z - L v +
    progress lo r v * (f*(L v*gv v z - Lp v*z*gz v z) +
    e*(L v*jv v z - Lp v*z*jz v z) + m*(L v*pv v z - Lp v*z*pz v z)) +
    L v*(f^2+e^2+m^2)/(2*(r-lo))

def surplus (lo r : ℝ) (L Lp : ℝ → ℝ) (h hv hz g gv gz j jv jz p pv pz : ℝ → ℝ → ℝ)
    (v f e m z t c ℓ μ ν ω q : ℝ) : ℝ :=
  drift lo r L Lp hv hz gv gz jv jz pv pz v f e m z + v*t - c +
    ℓ*(h v z + extra lo r v f e m - v) + μ*(g v z - f) + ν*(j v z - e) +
    ω*(p v z - m) + q*(v*t/r - c)

def Prices (lo r : ℝ) (L Lp : ℝ → ℝ)
    (h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ) : Prop :=
  ∀ v ∈ Icc lo r, ∀ f ∈ Icc (-0.2:ℝ) 0.8, ∀ e m : ℝ, ∀ ξ ∈ Icc (0:ℝ) 1,
    ∃ ℓ μ ν ω q : ℝ, 0 ≤ q ∧ q ≤ 4 ∧ (ξ = 1 → 0.22 ≤ q) ∧
    ∀ z ∈ Icc (0:ℝ) 1,
      let t := curv lo r hz hzz gz gzz jz jzz pz pzz v f e m ξ
      let W := curv lo r hz hzz gz gzz jz jzz pz pzz v f e m z
      (z ≤ ξ → 0 < surplus lo r L Lp h hv hz g gv gz j jv jz p pv pz v f e m z t W ℓ μ ν ω q) ∧
      (ξ ≤ z → 0 < surplus lo r L Lp h hv hz g gv gz j jv jz p pv pz v f e m z t t ℓ μ ν ω q)

end Spencer.Empirical.Wide
