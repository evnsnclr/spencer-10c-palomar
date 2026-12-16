module

public import Spencer.Empirical.Trace
public import Spencer.Empirical.WideContact
public import Spencer.Empirical.WideObstruction

@[expose] public section

/-! # No interior minimum for an empirical row budget -/
open Finset Set Module
noncomputable section
namespace Spencer.Empirical.Wide
open Global (MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {v f e m : ℝ} {z : Fin n → ℝ}
variable {lo : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}
open Filter Topology
open Global (Jet)
variable {β β' : ℝ → ℝ}
variable {X : Type*} {H : Set X} {U : X → ℝ} {Y : X → Fin n → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem no_min (sh : MovingSmooth L Lp h hv hz hzz) (sg : MovingSmooth L Lp g gv gz gzz)
    (sj : MovingSmooth L Lp j jv jz jzz) (sp : MovingSmooth L Lp p pv pz pzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (ss : Shift lo (59/200) β β') (rk : Rank lo (59/200) β β' h hz hzz g gz gzz j jz jzz p pz pzz)
    (pr : Prices lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    (hc : ∀ v f e m : ℝ, Continuous (curv lo (59/200) hz hzz gz gzz jz jzz pz pzz v f e m))
    (hn : 18 ≤ n) {x : X} (hx : feasible H U Y lo β L h g j p x v)
    (hm : ∀ x' v', feasible H U Y lo β L h g j p x' v' → v ≤ v') (hlt : lo < v)
    (G : E) (b : Fin n → E) (hk : 1+n*U x ≤ (finrank ℝ E : ℝ)*(59/200))
    (hb : ∀ i, ‖b i‖^2 ≤ (finrank ℝ E : ℝ) - 1 - n*U x)
    (step : ∀ w : E, ∃ f : ℝ → X, f 0 = x ∧ (∀ᶠ t in 𝓝 0, f t ∈ H) ∧
      Jet (fun t => U (f t)) (inner ℝ G w) (-2 * ‖w‖ ^ 2) ∧
      ∀ i t, Y (f t) i = Y x i + t * inner ℝ (b i) w) : False := by
  classical

  have hn₀ : 0 < n := by omega
  let z := fun i => frac L v (Y x i)
  let f₀ := moment L g v (Y x)
  let e := moment L j v (Y x)
  let m := moment L p v (Y x)
  have hV := hx.2.1
  have hU := hx.2.2.1
  have hZ : ∀ i, z i ∈ Icc (0:ℝ) 1 := fun i => range_frac sh shape hV (hx.2.2.2.1 i)
  have hcontact : objective lo (59/200) L h g j p v (Y x) = 0 := by
    have hh := mean_bound hV (z:=z) (h:=h) (f:=f₀) (e:=e) (m:=m) hx.2.2.2.2
    have hs := fixed_limit sh shape hV hZ hh (spare ss hn hV hU hk).2
    obtain ⟨w,hw,hwG,_,hfix⟩ := survivor G 0 b (fun i => z i = 1) _ hb hs
    obtain ⟨f,hf,hH,hj,hy⟩ := step w
    rw [hwG] at hj
    have hd : -2*‖w‖^2 < 0 := mul_neg_of_neg_of_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hw) 2)
    obtain ⟨V,h₀,he,hv⟩ := ss.lift hn hV (by rw [hf]; exact hU) hj
    exact (contact sh sg sj sp shape hx hm hlt hf hH h₀ he hv
      (mul_neg_of_neg_of_pos hd (ss.rate_pos hn hV)) hy hfix).1

  apply obstruction sh shape ss rk pr hn hV hZ (moment_sum hn₀ L g v (Y x))
    (moment_sum hn₀ L j v (Y x)) (moment_sum hn₀ L p v (Y x)) hcontact
    (hc v f₀ e m) hU (Y x) (fun _ => rfl) G b hk hb
  intro w hwG hfix
  by_cases hw : w = 0
  · simp [hw]
  obtain ⟨f,hf,hH,hj,hy⟩ := step w
  rw [hwG] at hj
  have hd : -2*‖w‖^2 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hw) 2)
  obtain ⟨V,h₀,he,hv⟩ := ss.lift hn hV (by rw [hf]; exact hU) hj
  have hloc := (contact sh sg sj sp shape hx hm hlt hf hH h₀ he hv
    (mul_neg_of_neg_of_pos hd (ss.rate_pos hn hV)) hy hfix).2
  have hY (i : Fin n) :
      Jet (fun t => Y (f t) i) (inner ℝ (b i) w) 0 := by
    simp_rw [hy]
    exact Jet.affine _ _
  have hres := rankInput lo (59/200) (v:=V) (y:=fun t => Y (f t))
    sh sg sj sp hn₀ hv (by rw [h₀]; exact pos_L sh shape hV) hY hloc
  dsimp only at hres
  rw [hf,h₀] at hres
  exact hres

end Spencer.Empirical.Wide
