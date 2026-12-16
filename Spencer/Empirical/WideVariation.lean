module

public import Spencer.Empirical.WideVariationJet

@[expose] public section

/-!
# Centered second variation at a constrained minimum

Stationarity removes any multiple of the common gradient from the first
derivatives of the three moments. This freedom is used separately for each
moment while retaining all three squares in the curvature bound.
-/

noncomputable section
namespace Spencer.Empirical.Wide
open Finset
open Global (Jet MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {L Lp : ℝ → ℝ}
  {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}
  {v : ℝ → ℝ} {y : ℝ → Fin n → ℝ} {b d s : ℝ} {a : Fin n → ℝ}

private lemma row_identity (lo r : ℝ) (L Lp : ℝ → ℝ)
    (hv hz hzz gv gz gzz jv jz jzz pv pz pzz : ℝ → ℝ → ℝ)
    (v f e m b z a : ℝ) (hL : 0 < L v) :
    L v * (rowSecond L Lp hv hz hzz v z a b +
      progress lo r v * (f * rowSecond L Lp gv gz gzz v z a b +
        e * rowSecond L Lp jv jz jzz v z a b + m * rowSecond L Lp pv pz pzz v z a b) +
      (b*(f^2+e^2+m^2)/(2*(r-lo)) - b)) =
    b * drift lo r L Lp hv hz gv gz jv jz pv pz v f e m z +
      2 * (curv lo r hz hzz gz gzz jz jzz pz pzz v f e m z * a^2) := by
  unfold rowSecond drift curv
  field_simp
  ring

private lemma sum_identity (lo r : ℝ) (L Lp : ℝ → ℝ)
    (hv hz hzz gv gz gzz jv jz jzz pv pz pzz : ℝ → ℝ → ℝ)
    (v f e m b : ℝ) (Y a : Fin n → ℝ) (hL : 0 < L v) :
    L v * (rowSum L Lp hv hz hzz v Y a b +
      progress lo r v * (f * rowSum L Lp gv gz gzz v Y a b +
        e * rowSum L Lp jv jz jzz v Y a b + m * rowSum L Lp pv pz pzz v Y a b) +
      n * (b*(f^2+e^2+m^2)/(2*(r-lo)) - b)) =
    b * (∑ i, drift lo r L Lp hv hz gv gz jv jz pv pz v f e m (frac L v (Y i))) +
      2 * ∑ i, curv lo r hz hzz gz gzz jz jzz pz pzz v f e m (frac L v (Y i)) * (a i)^2 := by
  have hx := Finset.sum_congr (s₁ := univ) rfl (fun (i : Fin n) _ =>
    row_identity lo r L Lp hv hz hzz gv gz gzz jv jz jzz pv pz pzz v f e m b (frac L v (Y i)) (a i) hL)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hx
  exact hx

private lemma second_identity (l u n f e m H G J P g j p c b : ℝ) (hl : 0 < l) (hn : 0 < n) :
    l * (H + n * (u * (f * (G / n) + e * (J / n) + m * (P / n) +
      ((2/l * g / n)^2 + (2/l * j / n)^2 + (2/l * p / n)^2)) + c) - n*b) =
    l * (H + u * (f * G + e * J + m * P) + n * (c - b)) +
      4 * u / (n * l) * (g^2+j^2+p^2) := by
  field_simp
  ring

private lemma first_identity (l u n f e m h g j p : ℝ) (hl : 0 < l) (hn : 0 < n)
    (hx : 2/l*h + n * (u * (f * (2/l*g/n) + e * (2/l*j/n) + m * (2/l*p/n))) = 0) :
    h + u*(f*g + e*j + m*p) = 0 := by
  apply (mul_eq_zero.mp (show 2/l * (h + u*(f*g + e*j + m*p)) = 0 by
    rw [← hx]
    field_simp)).resolve_left (by positivity)

private lemma center (lo r : ℝ) (L : ℝ → ℝ) (hz gz jz pz mz : ℝ → ℝ → ℝ)
    (v f e m : ℝ) (Y a : Fin n → ℝ) (ζ : ℝ)
    (he : slope L hz v Y a + progress lo r v *
      (f * slope L gz v Y a + e * slope L jz v Y a + m * slope L pz v Y a) = 0) :
    (∑ i, (Y i * (mz v (frac L v (Y i)) -
      ζ * grad lo r hz gz jz pz v f e m (frac L v (Y i)))) * a i) =
    slope L mz v Y a := by
  calc
    _ = slope L mz v Y a - ζ * (slope L hz v Y a + progress lo r v *
        (f * slope L gz v Y a + e * slope L jz v Y a + m * slope L pz v Y a)) := by
      simp only [slope,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      unfold grad
      ring
    _ = _ := by rw [he,mul_zero,sub_zero]

/-- Tangency of the combined gradient, allowing a singular rank certificate. -/
theorem stationary (lo r : ℝ) (sh : MovingSmooth L Lp h hv hz hzz)
    (sg : MovingSmooth L Lp g gv gz gzz) (sj : MovingSmooth L Lp j jv jz jzz)
    (sp : MovingSmooth L Lp p pv pz pzz)
    (hn : 0 < n) (hV : Jet v 0 b)
    (hL : 0 < L (v 0)) (hy : ∀ i, Jet (fun t => y t i) (a i) 0)
    (hm : IsLocalMin (fun t => objective lo r L h g j p (v t) (y t)) 0) :
    let w := v 0
    let f := moment L g w (y 0)
    let e := moment L j w (y 0)
    let m := moment L p w (y 0)
    let z := fun i => frac L w (y 0 i)
    (∑ i, (y 0 i * grad lo r hz gz jz pz w f e m (z i)) * a i) = 0 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h := differential lo r sh sg sj sp hV hL hy hm
  intro w f e m z
  have he := first_identity _ _ _ _ _ _ _ _ _ _ hL hn' h.1
  calc
    _ = slope L hz w (y 0) a + progress lo r w *
        (f * slope L gz w (y 0) a + e * slope L jz w (y 0) a + m * slope L pz w (y 0) a) := by
      simp only [slope,mul_sum,← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      dsimp only [z,grad]
      ring
    _ = _ := he

theorem variation (lo r : ℝ) (sh : MovingSmooth L Lp h hv hz hzz)
    (sg : MovingSmooth L Lp g gv gz gzz) (sj : MovingSmooth L Lp j jv jz jzz)
    (sp : MovingSmooth L Lp p pv pz pzz)
    (hn : 0 < n) (hV : Jet v 0 (-2*d*s))
    (hL : 0 < L (v 0)) (hy : ∀ i, Jet (fun t => y t i) (a i) 0)
    (hm : IsLocalMin (fun t => objective lo r L h g j p (v t) (y t)) 0)
    (ζ₁ ζ₂ ζ₃ : ℝ) :
    let w := v 0
    let f := moment L g w (y 0)
    let e := moment L j w (y 0)
    let m := moment L p w (y 0)
    let z := fun i => frac L w (y 0 i)
    s * (∑ i, drift lo r L Lp hv hz gv gz jv jz pv pz w f e m (z i)) * d ≤
      (∑ i, curv lo r hz hzz gz gzz jz jzz pz pzz w f e m (z i) * (a i)^2) +
      2 * progress lo r w / (n * L w) *
        ((∑ i, (y 0 i * (gz w (z i) - ζ₁ * grad lo r hz gz jz pz w f e m (z i))) * a i)^2 +
         (∑ i, (y 0 i * (jz w (z i) - ζ₂ * grad lo r hz gz jz pz w f e m (z i))) * a i)^2 +
         (∑ i, (y 0 i * (pz w (z i) - ζ₃ * grad lo r hz gz jz pz w f e m (z i))) * a i)^2) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h := differential lo r sh sg sj sp hV hL hy hm
  intro w f e m z
  have he := first_identity _ _ _ _ _ _ _ _ _ _ hL hn' h.1
  dsimp only [z]
  rw [center lo r L hz gz jz pz gz w f e m _ _ ζ₁ he,
    center lo r L hz gz jz pz jz w f e m _ _ ζ₂ he,
    center lo r L hz gz jz pz pz w f e m _ _ ζ₃ he]
  have h₂ := mul_nonneg hL.le h.2
  rw [second_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hn',
    sum_identity lo r L Lp hv hz hzz gv gz gzz jv jz jzz pv pz pzz w f e m _ _ _ hL] at h₂
  dsimp only [w,f,e,m] at *
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

end Spencer.Empirical.Wide
