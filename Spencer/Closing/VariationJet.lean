module

public import Spencer.Closing.Data
public import Spencer.Global.MarginJet

@[expose] public section

/-!
# Derivatives of a variational upper bound with a centered square

Only the first derivative of the centered sum enters the final inequality.
The denominator can therefore vary along the path.
-/

open Filter Topology
noncomputable section
namespace Spencer.Closing.Barrier
open Global (Jet)

theorem square_test {A B F V : ℝ → ℝ} {a a₂ b b₂ f f₂ D : ℝ}
    (hv : 0 < V 0) (hj : Jet V 0 (-2*D))
    (ha : Jet A (a / √(V 0)) (a₂ / V 0))
    (hb : Jet B (b / √(V 0)) b₂) (hf : Jet F f f₂)
    (hb₀ : B 0 = 0) (hf₀ : 0 < F 0)
    (hm : IsLocalMin (fun x => (A x + (B x)^2/(2*F x)) / V x) 0) :
    a = 0 ∧ 0 ≤ a₂ + b^2/F 0 + 2*D*A 0 := by
  have hf₂ := (hf.const_mul 2).inv (by positivity)
  have h₁ := (hb.mul hb).mul hf₂
  have h₂ : Jet (fun x => (B x)^2/(2*F x)) 0 ((b^2/F 0)/V 0) := by
    simp only [hb₀,mul_zero,zero_mul,add_zero,zero_add] at h₁
    rw [show (fun x => (B x)^2/(2*F x)) = (fun x => B x * B x * (2*F x)⁻¹)
        from funext (fun _ => by rw [sq,div_eq_mul_inv])]
    refine h₁.congr rfl ?_
    rw [show 2*(b/√(V 0))*(b/√(V 0)) = 2*(b/√(V 0))^2 by ring,
      div_pow,Real.sq_sqrt hv.le]
    field_simp
  have h₃ := (ha.add h₂).mul (hj.inv hv.ne')
  have h₄ : Jet (fun x => (A x + (B x)^2/(2*F x))/V x)
      ((a/√(V 0))/V 0) ((a₂ + b^2/F 0 + 2*D*A 0)/(V 0)^2) := by
    rw [show (fun x => (A x+(B x)^2/(2*F x))/V x) =
      (fun x => (A x+(B x)^2/(2*F x)) * (V x)⁻¹) from funext (fun _ => div_eq_mul_inv _ _)]
    refine h₃.congr (by simp [div_eq_mul_inv]) ?_
    rw [hb₀]
    field_simp
    ring
  have h₅ := h₄.first.deriv.symm.trans hm.deriv_eq_zero
  have h₆ := h₄.nonneg hm
  rw [div_eq_zero_iff] at h₅
  have h₇ := h₅.resolve_right hv.ne'
  rw [div_eq_zero_iff] at h₇
  rw [le_div_iff₀ (pow_pos hv 2),zero_mul] at h₆
  exact ⟨h₇.resolve_right (Real.sqrt_pos.mpr hv).ne',h₆⟩

theorem support_row (m : Barrier) {V : ℝ → ℝ} {D : ℝ} (hv : 0 < V 0)
    (hj : Jet V 0 (-2*D)) (e y a : ℝ) :
    let t := y / √(V 0)
    let T := fun z => (y + z*a)/√(V z)
    ∃ (f : ℝ → ℝ) (u w r : ℝ),
      f 0 = m.p t ∧ (∀ᶠ z in 𝓝 0, m.p (T z) ≤ f z) ∧ Jet f u w ∧
      Jet (fun z => f z * (1 - (m.q (T z) - e)^2/2))
        (m.toBase.dY e t * a / √(V 0))
        ((m.toBase.ddY e t * a^2 + m.toBase.dY e t * t * D)/V 0) ∧
      Jet (fun z => f z * (m.q (T z) - e))
        (m.toBase.dB e t * a / √(V 0)) r := by
  intro t T
  have hT : Jet T (a / √(V 0)) (t*D / V 0) := by
    refine (Global.MarginData.arg_jet hj rfl hv y a).congr rfl ?_
    unfold t
    ring
  have h₀ : T 0 = t := by simp [T,t]
  obtain ⟨f,hf,ha,hp,hy,r,hb⟩ := m.support T _ _ hT e
  rw [h₀] at hf hy hb
  refine ⟨f,_,_,r,hf,ha,hp,hy.congr (by ring) ?_,hb.congr (by ring) rfl⟩
  rw [div_pow,Real.sq_sqrt hv.le]
  ring

end Spencer.Closing.Barrier
