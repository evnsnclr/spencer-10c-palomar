module

public import Spencer.Empirical.WideRankInput

@[expose] public section

/-! # Shape and matrix rank tests for the three-moment empirical correction -/
open Finset Set
namespace Spencer.Empirical.Wide

def rankAt (lo r : ℝ) (hz hzz gz gzz jz jzz pz pzz : ℝ → ℝ → ℝ)
    (v z τ : ℝ) (X : Fin 3 → Fin 3 → ℝ) (Y : Fin 3 → ℝ) (f e m : ℝ) : Prop :=
  let W := curv lo r hz hzz gz gzz jz jzz pz pzz v f e m z
  let H := grad lo r hz gz jz pz v f e m z
  2 * progress lo r v * z * (∑ l, ((∑ j, X l j * slopes gz jz pz v z j) - Y l * H)^2) <
    (τ - loss X) * W

structure Shape (lo r : ℝ) (L Lp : ℝ → ℝ)
    (h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ) : Prop where
  L_pos : 0 < L r
  Lp_neg : ∀ v ∈ Icc lo r, Lp v < 0
  h_zero : ∀ v ∈ Icc lo r, h v 0 = 0
  g_zero : ∀ v ∈ Icc lo r, g v 0 = 0
  j_zero : ∀ v ∈ Icc lo r, j v 0 = 0
  p_zero : ∀ v ∈ Icc lo r, p v 0 = 0
  hz_pos : ∀ v ∈ Icc lo r, ∀ z ∈ Icc (0:ℝ) 1, 0 < hz v z
  fixed : ∀ v ∈ Icc lo r, 0.705 ≤ h v 1

def Rank (lo r : ℝ) (β β' : ℝ → ℝ)
    (h hz hzz g gz gzz j jz jzz p pz pzz : ℝ → ℝ → ℝ) : Prop :=
  ∀ v ∈ Icc lo r, ∀ {n : ℕ}, 0 < n → ∀ z : Fin n → ℝ, (∀ i, z i ∈ Icc (0:ℝ) 1) →
    (∑ i, h v (z i)) ≤ n * v →
    ∀ f e m : ℝ, (∑ i, g v (z i)) = n * f → (∑ i, j v (z i)) = n * e →
      (∑ i, p v (z i)) = n * m →
    f ∈ Icc (-0.2:ℝ) 0.8 ∧
      ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ (1/r - 1)*v*β' v - β v ∧ τ ≤ (1-β v)/r - 1 ∧
        ∃ (X : Fin 3 → Fin 3 → ℝ) (Y : Fin 3 → ℝ), loss X ≤ τ ∧
          ∀ x ∈ Icc (0:ℝ) 1,
            let W := curv lo r hz hzz gz gzz jz jzz pz pzz v f e m x
            let H := grad lo r hz gz jz pz v f e m x
            0 < W ∧ 2 * progress lo r v * x *
              (∑ l, ((∑ k, X l k * slopes gz jz pz v x k) - Y l * H)^2) ≤ (τ - loss X) * W

end Spencer.Empirical.Wide
