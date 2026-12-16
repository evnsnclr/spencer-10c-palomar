module

public import Spencer.Empirical.WideCompact
public import Spencer.Empirical.WideVariation
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-! # Contact with the empirical constraint at a resource minimum -/
open Finset Set Module
noncomputable section
namespace Spencer.Empirical.Wide
open Global (MovingSmooth)
open Global.Moving (frac)

variable {n : ℕ} {v f e m : ℝ} {z : Fin n → ℝ}
variable {lo : ℝ} {L Lp : ℝ → ℝ} {h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz : ℝ → ℝ → ℝ}
open Filter Topology
open Global (Jet)
open Global.Moving (cont_L)
variable {β β' : ℝ → ℝ}
variable {X : Type*} {H : Set X} {U : X → ℝ} {Y : X → Fin n → ℝ}

theorem strict_peak {f : ℝ → ℝ} {d : ℝ} (hf : Jet f 0 d) (hd : d < 0) :
    ∀ᶠ t in 𝓝 0, t ≠ 0 → f t < f 0 := by
  have hne : ∀ᶠ t in 𝓝[≠] (0:ℝ), deriv f t ≠ 0 := hf.second.eventually_ne hd.ne
  have hmax : ∀ᶠ t in 𝓝 0, f t ≤ f 0 := hf.localMax hd
  filter_upwards [hmax,eventually_nhdsWithin_iff.1 hne,eventually_eventually_nhds.mpr hmax]
    with t ht hne' hm
  intro h
  refine lt_of_le_of_ne ht ?_
  intro he
  have hloc : IsLocalMax f t := by
    filter_upwards [hm] with s hs
    exact hs.trans he.ge
  exact hne' h hloc.deriv_eq_zero


theorem contact (sh : MovingSmooth L Lp h hv hz hzz) (sg : MovingSmooth L Lp g gv gz gzz)
    (sj : MovingSmooth L Lp j jv jz jzz) (sp : MovingSmooth L Lp p pv pz pzz)
    (shape : Shape lo (59/200) L Lp h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz)
    {x : X} (hx : feasible H U Y lo β L h g j p x v)
    (hm : ∀ x' v', feasible H U Y lo β L h g j p x' v' → v ≤ v') (hlt : lo < v)
    {f : ℝ → X} (hf : f 0 = x) (hH : ∀ᶠ t in 𝓝 0, f t ∈ H)
    {d : ℝ} {V : ℝ → ℝ} (h0 : V 0 = v) (heq : ∀ᶠ t in 𝓝 0, U (f t) = offset n β (V t))
    (hU : Jet V 0 d) (hd : d < 0)
    {α : Fin n → ℝ} (hY : ∀ i t, Y (f t) i = Y x i + t * α i)
    (hfix : ∀ i, frac L v (Y x i) = 1 → α i = 0) :
    objective lo (59/200) L h g j p v (Y x) = 0 ∧
      IsLocalMin (fun t => objective lo (59/200) L h g j p (V t) (Y (f t))) 0 := by
  have hV := hx.2.1
  have hL := pos_L sh shape hV
  have hY' (i : Fin n) : ContinuousAt (fun t => Y (f t) i) 0 := by
    simp_rw [hY]
    fun_prop

  have hlevel : ∀ᶠ t in 𝓝 0, lo ≤ V t ∧ V t ≤ v := by
    have h₀ : lo < V 0 := by rwa [h0]
    filter_upwards [hU.continuous.eventually (lt_mem_nhds h₀), hU.localMax hd] with t ht ht'
    exact ⟨le_of_lt ht,ht'.trans_eq h0⟩
  have hrow (i : Fin n) : ∀ᶠ t in 𝓝 0, Y (f t) i ^ 2 ≤ L (V t) := by
    have hi := hx.2.2.2.1 i
    by_cases h : Y x i ^ 2 = L v
    · have hα := hfix i (by unfold frac; rw [h,div_self hL.ne'])
      filter_upwards [hlevel] with t ht
      rw [hY,hα,mul_zero,add_zero]
      exact hi.trans (anti_L sh shape ⟨ht.1,ht.2.trans hV.2⟩ hV ht.2)
    have hop : Y (f 0) i ^ 2 < L (V 0) := by
      rw [hf,h0]
      exact lt_of_le_of_ne hi h
    exact (Tendsto.eventually_lt ((hY' i).pow 2).tendsto
      ((cont_L sh).continuousAt.comp hU.continuous).tendsto hop).mono fun _ h => h.le
  let F := fun t => objective lo (59/200) L h g j p (V t) (Y (f t))
  have he : F 0 = objective lo (59/200) L h g j p v (Y x) := by simp [F,hf,h0]
  have he' : ∀ᶠ t in 𝓝 0, t ≠ 0 → 0 < F t := by
    filter_upwards [hH,hlevel,eventually_all.mpr hrow,strict_peak hU hd,heq] with t hh ht hy hp hu
    intro ht'
    by_contra! hn
    have hle := hm (f t) (V t) ⟨hh,⟨ht.1,ht.2.trans hV.2⟩,hu,hy,hn⟩
    exact (hp ht').not_ge (by rwa [h0])
  have hc : ContinuousAt F 0 :=
    objective_cont (Y:=fun t => Y (f t)) (U:=V) (lo:=lo) sh sg sj sp hU.continuous hY'
      (by rw [h0]; exact hL)
  have hzero : F 0 = 0 := by
    have hpos : ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 < F t := eventually_nhdsWithin_iff.2 he'
    exact le_antisymm (he.le.trans hx.2.2.2.2)
      (ge_of_tendsto (show Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) from hc.continuousWithinAt) (hpos.mono fun _ h => h.le))
  refine ⟨he.symm.trans hzero,?_⟩
  · change ∀ᶠ t in 𝓝 0, F 0 ≤ F t
    filter_upwards [he'] with t ht
    rcases eq_or_ne t 0 with rfl | h
    · exact le_rfl
    exact hzero.le.trans (ht h).le

end Spencer.Empirical.Wide

