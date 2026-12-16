module

public import Spencer.Empirical.VariationJet
public import Spencer.Empirical.WideParams

@[expose] public section

/-!
# Differentiation of three moving empirical moments

The derivatives of the moments can be nonzero along a resource tangent.
Each therefore contributes a positive squared first derivative to the
second variation. We retain these terms before centering.
-/
noncomputable section
namespace Spencer.Empirical.Wide
open Finset
open Global (Jet MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {L Lp : ℝ → ℝ}
  {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}
  {v : ℝ → ℝ} {y : ℝ → Fin n → ℝ} {b : ℝ} {a : Fin n → ℝ}

def slope (L : ℝ → ℝ) (hz : ℝ → ℝ → ℝ) (v : ℝ) (y a : Fin n → ℝ) :=
  ∑ i, (hz v (frac L v (y i)) * y i) * a i

theorem moment_jet (s : MovingSmooth L Lp g gv gz gzz)
    (hu : Jet v 0 b) (hL : 0 < L (v 0)) (hy : ∀ i, Jet (fun t => y t i) (a i) 0) :
    Jet (fun t => moment L g (v t) (y t))
      (2 / L (v 0) * slope L gz (v 0) (y 0) a / n)
      (rowSum L Lp gv gz gzz (v 0) (y 0) a b / n) :=
  (surface_sum_jet s hu hL hy).div_const n

theorem extra_jet {f e m : ℝ → ℝ} {df de dm k l w : ℝ} (lo r : ℝ) (hu : Jet v 0 b)
    (hf : Jet f df k) (he : Jet e de l) (hm : Jet m dm w) :
    Jet (fun t => extra lo r (v t) (f t) (e t) (m t))
      (progress lo r (v 0) * (f 0 * df + e 0 * de + m 0 * dm))
      (progress lo r (v 0) * (f 0 * k + e 0 * l + m 0 * w + (df^2+de^2+dm^2)) +
        b * ((f 0)^2+(e 0)^2+(m 0)^2) / (2*(r-lo))) := by
  simp only [extra,progress,sq]
  refine ((((hu.sub (Jet.const lo)).div_const (r-lo)).mul
    (((hf.mul hf).add (he.mul he)).add (hm.mul hm))).div_const 2).congr ?_ ?_
  all_goals simp only [div_eq_mul_inv,mul_inv]; ring

theorem objective_eq (lo r : ℝ) (L : ℝ → ℝ) (h g j p : ℝ → ℝ → ℝ) (v : ℝ) (y : Fin n → ℝ) :
    objective lo r L h g j p v y =
      (∑ i, h v (frac L v (y i))) +
      n * extra lo r v (moment L g v y) (moment L j v y) (moment L p v y) - n*v := by
  simp only [objective,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem differential (lo r : ℝ) (sh : MovingSmooth L Lp h hv hz hzz)
    (sg : MovingSmooth L Lp g gv gz gzz) (sj : MovingSmooth L Lp j jv jz jzz)
    (sp : MovingSmooth L Lp p pv pz pzz)
    (hu : Jet v 0 b) (hL : 0 < L (v 0)) (hy : ∀ i, Jet (fun t => y t i) (a i) 0)
    (hm : IsLocalMin (fun t => objective lo r L h g j p (v t) (y t)) 0) :
    let w := v 0
    let Y := y 0
    let f := moment L g w Y
    let e := moment L j w Y
    let m := moment L p w Y
    let t := 2 / L w
    let u := progress lo r w
    let df := t * slope L gz w Y a / n
    let de := t * slope L jz w Y a / n
    let dm := t * slope L pz w Y a / n
    t * slope L hz w Y a + n * (u * (f * df + e * de + m * dm)) = 0 ∧
    0 ≤ rowSum L Lp hv hz hzz w Y a b + n *
      (u * (f * (rowSum L Lp gv gz gzz w Y a b / n) +
        e * (rowSum L Lp jv jz jzz w Y a b / n) + m * (rowSum L Lp pv pz pzz w Y a b / n) +
        (df^2+de^2+dm^2)) +
      b * (f^2+e^2+m^2) / (2*(r-lo))) - n*b := by
  have hh := surface_sum_jet sh hu hL hy
  have he := extra_jet lo r hu (moment_jet sg hu hL hy) (moment_jet sj hu hL hy)
    (moment_jet sp hu hL hy)
  have ht := (hh.add (he.const_mul n)).sub (hu.const_mul n)
  simp only [objective_eq] at hm
  have hx := ht.first.deriv.symm.trans hm.deriv_eq_zero
  rw [mul_zero,sub_zero] at hx
  exact ⟨hx,ht.nonneg hm⟩

end Spencer.Empirical.Wide
