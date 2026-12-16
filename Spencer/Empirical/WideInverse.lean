module

public import Spencer.Global.Jet
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # Local inversion at a stationary point

The inverse only needs to exist near the current value. Minimizing in
the product of the cube and the resource interval avoids choosing a
global smooth extension of the inverse. -/
open Filter Topology
noncomputable section
namespace Spencer.Empirical.Wide
open Global (Jet)

theorem lift_jet {F D u : ℝ → ℝ} {v d : ℝ}
    (hd : ∀ x, HasDerivAt F (D x) x) (hreg : Differentiable ℝ D)
    (hD : D v ≠ 0) (hu : u 0 = F v) (hj : Jet u 0 d) :
    ∃ V : ℝ → ℝ, V 0 = v ∧ (∀ᶠ t in 𝓝 0, u t = F (V t)) ∧
      Jet V 0 (d * (D v)⁻¹) := by
  have hs (x : ℝ) : HasStrictDerivAt F (D x) x :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall hd) (hreg x).continuousAt
  let g := (hs v).localInverse F (D v) v hD
  have hl : ∀ᶠ x in 𝓝 v, g (F x) = x := (hs v).eventually_left_inverse hD
  have hg : ∀ᶠ y in 𝓝 (F v), HasDerivAt g (D (g y))⁻¹ y := by
    rw [← (hs v).map_nhds_eq hD,eventually_map]
    filter_upwards [hl,eventually_eventually_nhds.mpr hl,(hreg v).continuousAt.eventually_ne hD]
      with x he hi hx
    rw [he]
    exact ((hs x).to_local_left_inverse hx hi).hasDerivAt
  let V := g ∘ u
  have he : V 0 = v := by simpa only [V,Function.comp_apply,hu] using hl.self_of_nhds
  have hlim : Tendsto u (𝓝 0) (𝓝 (F v)) := hu ▸ hj.continuous.tendsto
  refine ⟨V,he,(hlim.eventually ((hs v).eventually_right_inverse hD)).mono
    (fun _ h => h.symm),?_⟩
  have ha : ∀ᶠ t in 𝓝 0, HasDerivAt g (D (V t))⁻¹ (u t) := hlim.eventually hg
  have hv := ha.self_of_nhds.comp 0 hj.first
  have hb := ((hreg (V 0)).hasDerivAt.comp 0 hv).inv
    (show (D ∘ V) 0 ≠ 0 by rw [Function.comp_apply,he]; exact hD)
  obtain ⟨du,hdu,hdu0,hdu'⟩ := hj
  refine ⟨fun t => (D (V t))⁻¹ * du t,?_,by simp [hdu0],?_⟩
  · filter_upwards [ha,hdu] with t ht ht'
    exact ht.comp t ht'
  · simpa only [Function.comp_apply,Pi.inv_apply,hdu0,mul_zero,zero_mul,zero_add,he,mul_comm]
      using hb.fun_mul hdu'

end Spencer.Empirical.Wide
