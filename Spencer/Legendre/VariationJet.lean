module

public import Spencer.Legendre.Data
public import Spencer.Closing.VariationJet

@[expose] public section

/-!
# Derivatives of a variational upper bound with a centered square

Only the first derivative of the centered sum enters the final inequality.
The denominator can therefore vary along the path.
-/

open Filter Topology
noncomputable section
namespace Spencer.Legendre.Barrier
open Global (Jet)

theorem support_row (m : Barrier) {V : ℝ → ℝ} {D : ℝ} (hv : 0 < V 0)
    (hj : Jet V 0 (-2*D)) (e y a : ℝ) :
    let t := y / √(V 0)
    let T := fun z => (y + z*a)/√(V z)
    ∃ (f : ℝ → ℝ) (u w r : ℝ),
      f 0 = m.p t ∧ (∀ᶠ z in 𝓝 0, m.p (T z) ≤ f z) ∧ Jet (fun z => f z + m.j (T z)) u w ∧
      Jet (fun z => m.toBase.YF e (T z) (f z))
        (m.toBase.dY e t * a / √(V 0))
        ((m.toBase.ddY e t * a^2 + m.toBase.dY e t * t * D)/V 0) ∧
      Jet (fun z => m.toBase.BF e (T z) (f z))
        (m.toBase.dB e t * a / √(V 0)) r := by
  intro t T
  have hT : Jet T (a / √(V 0)) (t*D / V 0) := by
    refine (Global.MarginData.arg_jet hj rfl hv y a).congr rfl ?_
    unfold t
    ring
  have h₀ : T 0 = t := by simp [T,t]
  obtain ⟨f,hf,ha,⟨_,_,hp⟩,hy,r,hb⟩ := m.support T _ _ hT e
  rw [h₀] at hf hy hb
  refine ⟨f,_,_,r,hf,ha,hp,hy.congr (by ring) ?_,hb.congr (by ring) rfl⟩
  rw [div_pow,Real.sq_sqrt hv.le]
  ring

end Spencer.Legendre.Barrier
