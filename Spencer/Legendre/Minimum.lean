module

public import Spencer.Legendre.Mass
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # A minimizer on the set of admissible margins -/
open Filter Set Topology Finset
noncomputable section
namespace Spencer.Legendre.Barrier

variable {ι X : Type*} [Fintype ι] [Nonempty ι] (m : Barrier)
  (H : Set X) (V : X → ℝ) (Y : X → ι → ℝ) (lo hi : ℝ)

def feasible (x : X) : Prop :=
  x ∈ H ∧ V x ∈ Icc lo hi ∧ ∀ i, m.a * Real.sqrt (V x) ≤ Y x i

variable {H V Y lo hi}
omit [Fintype ι] [Nonempty ι] in
theorem divided (hlo : 0 < lo) {x : X} (hx : m.feasible H V Y lo hi x) (i : ι) :
    m.a ≤ Y x i / √(V x) := by
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (hlo.trans_le hx.2.1.1))).mpr (hx.2.2 i)

variable [TopologicalSpace X]

theorem cost_cont (hlo : 0 < lo) (hV : Continuous V)
    (hY : ∀ i, Continuous fun x => Y x i) :
    ContinuousOn (fun x => m.cost (V x) (Y x)) {x | m.feasible H V Y lo hi x} := by
  let U := {x | m.feasible H V Y lo hi x}
  let t := fun x i => Y x i / √(V x)
  have hv (x) (hx : x ∈ U) : 0 < V x := hlo.trans_le hx.2.1.1
  have ht (i) : ContinuousOn (fun x => t x i) U :=
    (hY i).continuousOn.div hV.sqrt.continuousOn
      (fun x hx => (Real.sqrt_pos.mpr (hv x hx)).ne')
  have hp (i) := m.p_cont.comp_continuousOn (ht i)
  have hu (i) := m.u_cont.comp_continuousOn (ht i)
  have hh (i) := m.h_cont.comp_continuousOn (ht i)
  have hj (i) := m.j_cont.comp_continuousOn (ht i)
  have hM : ContinuousOn (fun x => m.mass (t x)) U :=
    continuousOn_finsetSum _ fun i _ => (hp i).add (hj i)
  have he : ContinuousOn (fun x => m.avg (t x)) U :=
    (continuousOn_finsetSum _ fun i _ => hh i).div hM
      (fun x hx => (m.mass_pos (m.divided hlo hx)).ne')
  refine ContinuousOn.div ?_ hV.continuousOn (fun x hx => (hv x hx).ne')
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact (((hp i).sub (hu i)).add (he.mul (hh i))).sub
    (((he.pow 2).mul ((hp i).add (hj i))).div_const 2)

theorem min_exists (hlo : 0 < lo) (hH : IsCompact H) (hV : Continuous V)
    (hY : ∀ i, Continuous fun x => Y x i) {n : ℝ}
    (h0 : ∃ x, m.feasible H V Y lo hi x ∧ m.cost (V x) (Y x) < n) :
    ∃ x, m.feasible H V Y lo hi x ∧ m.cost (V x) (Y x) < n ∧
      ∀ z, m.feasible H V Y lo hi z → m.cost (V x) (Y x) ≤ m.cost (V z) (Y z) := by
  let U := {x | m.feasible H V Y lo hi x}
  have hc : IsCompact U := by
    have he : U = H ∩ ((V ⁻¹' Icc lo hi) ∩ ⋂ i, {x | m.a * Real.sqrt (V x) ≤ Y x i}) := by
      ext x
      simp only [U, feasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    rw [he]
    exact hH.inter_right ((isClosed_Icc.preimage hV).inter
      (isClosed_iInter fun i => isClosed_le (continuous_const.mul hV.sqrt) (hY i)))
  obtain ⟨z,hz,hz'⟩ := h0
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn ⟨z,hz⟩ (m.cost_cont hlo hV hY)
  exact ⟨x,hx,lt_of_le_of_lt (hm hz) hz',fun _ h => hm h⟩

end Spencer.Legendre.Barrier
