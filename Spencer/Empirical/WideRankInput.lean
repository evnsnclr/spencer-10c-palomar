module

public import Spencer.Empirical.WideVariation
public import Spencer.Empirical.WideScaledCut

@[expose] public section

/-! # Joint stationarity and second-order inequalities in the matrix trace format -/
open Finset
noncomputable section
namespace Spencer.Empirical.Wide
open Global (Jet MovingSmooth)
open Global.Moving (frac)

def slopes (gz jz pz : ℝ → ℝ → ℝ) (v z : ℝ) : Fin 3 → ℝ :=
  ![gz v z, jz v z, pz v z]

@[simp] theorem slopes_zero (gz jz pz : ℝ → ℝ → ℝ) (v z : ℝ) :
    slopes gz jz pz v z 0 = gz v z := rfl
@[simp] theorem slopes_one (gz jz pz : ℝ → ℝ → ℝ) (v z : ℝ) :
    slopes gz jz pz v z 1 = jz v z := rfl
@[simp] theorem slopes_two (gz jz pz : ℝ → ℝ → ℝ) (v z : ℝ) :
    slopes gz jz pz v z 2 = pz v z := rfl

variable {n : ℕ} {L Lp : ℝ → ℝ}
  {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}
  {v : ℝ → ℝ} {y : ℝ → Fin n → ℝ} {d s : ℝ} {a : Fin n → ℝ}

theorem rankInput (lo r : ℝ) (sh : MovingSmooth L Lp h hv hz hzz)
    (sg : MovingSmooth L Lp g gv gz gzz) (sj : MovingSmooth L Lp j jv jz jzz)
    (sp : MovingSmooth L Lp p pv pz pzz)
    (hn : 0 < n) (hV : Jet v 0 (-2*d*s))
    (hL : 0 < L (v 0)) (hy : ∀ i, Jet (fun t => y t i) (a i) 0)
    (hm : IsLocalMin (fun t => objective lo r L h g j p (v t) (y t)) 0) :
    let w := v 0
    let f := moment L g w (y 0)
    let e := moment L j w (y 0)
    let m := moment L p w (y 0)
    let z := fun i => frac L w (y 0 i)
    (∑ i, (y 0 i * grad lo r hz gz jz pz w f e m (z i)) * a i) = 0 ∧
    s * (∑ i, drift lo r L Lp hv hz gv gz jv jz pv pz w f e m (z i)) * d ≤
      (∑ i, curv lo r hz hzz gz gzz jz jzz pz pzz w f e m (z i) * (a i)^2) +
      2 * progress lo r w / (n * L w) *
        ∑ l : Fin 3, (∑ i, (y 0 i * slopes gz jz pz w (z i) l) * a i)^2 := by
  refine ⟨stationary lo r sh sg sj sp hn hV hL hy hm,?_⟩
  simpa only [zero_mul,sub_zero,Fin.sum_univ_three,slopes_zero,slopes_one,slopes_two] using
    variation lo r sh sg sj sp hn hV hL hy hm 0 0 0

end Spencer.Empirical.Wide
