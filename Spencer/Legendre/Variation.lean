module

public import Spencer.Legendre.Mass
public import Spencer.Legendre.VariationJet

@[expose] public section

/-!
# Centered variation of the homogeneous moment objective

A fixed value of the average gives an upper support for the score after
adding the squared centered sum. At the base point this term vanishes.
The first derivative centers the remaining rank-one form and the second
derivative bounds its size together with the row curvatures.
-/

open Filter Topology Finset
noncomputable section
namespace Spencer.Legendre.Barrier
open Global (Jet)

variable {ι : Type*} [Fintype ι] [Nonempty ι] (m : Barrier)

theorem variation {V : ℝ → ℝ} {D : ℝ} {y a : ι → ℝ}
    (hv : 0 < V 0) (hj : Jet V 0 (-2*D))
    (ht : ∀ i, m.a ≤ y i / √(V 0))
    (he : ∀ᶠ x in 𝓝 0, ∀ i, m.a ≤ (y i+x*a i)/√(V x))
    (hm : IsLocalMin (fun x => m.cost (V x) (fun i => y i+x*a i)) 0) :
    let t := fun i => y i/√(V 0)
    let e := m.avg t
    (∑ i, m.toBase.S e (t i))*D ≤ (∑ i, m.toBase.ddY e (t i)*(a i)^2) +
      (∑ i, (m.toBase.dB e (t i) - center e*m.toBase.dY e (t i))*a i)^2 / m.mass t := by
  intro t e
  let T := fun x i => (y i+x*a i)/√(V x)
  have h₀ : T 0 = t := by funext i; simp [T,t]
  choose f u w r hf hs hF hA hB using fun i => m.support_row hv hj e (y i) (a i)
  let F := fun x => ∑ i, (f i x + m.j (T x i))
  let A := fun x => ∑ i, m.toBase.YF e (T x i) (f i x)
  let B := fun x => ∑ i, m.toBase.BF e (T x i) (f i x)
  have hf₀ : F 0 = m.mass t := by
    simp only [F,h₀,hf,mass,Base.J,t]
  have ha₀ : A 0 = m.score t := by
    simp only [A,h₀,hf,score,Base.Y,e,t]
  have hb₀ : B 0 = 0 := by
    simpa only [B,h₀,hf,Base.B,e,t] using m.sum_B ht
  have hV : ∀ᶠ x in 𝓝 0, 0 < V x := hj.continuous.eventually (lt_mem_nhds hv)
  have hM : IsLocalMin (fun x => (A x + (B x)^2/(2*F x))/V x) 0 := by
    filter_upwards [hm,hV,he,eventually_all.mpr hs] with x hmx hvx htx hsx
    rw [ha₀,hb₀,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
    have hh : m.score t/V 0 ≤ m.score (T x)/V x := by
      rw [← h₀]
      exact hmx
    exact hh.trans (div_le_div_of_nonneg_right (m.score_le htx e (fun i => f i x) hsx) hvx.le)
  have hAj : Jet A ((∑ i, m.toBase.dY e (t i)*a i)/√(V 0))
      ((∑ i, (m.toBase.ddY e (t i)*(a i)^2 + m.toBase.dY e (t i)*t i*D))/V 0) := by
    rw [Finset.sum_div,Finset.sum_div]
    exact Jet.sum hA
  have hBj : Jet B ((∑ i, m.toBase.dB e (t i)*a i)/√(V 0)) (∑ i, r i) := by
    rw [Finset.sum_div]
    exact Jet.sum hB
  have hFj : Jet F (∑ i, u i) (∑ i, w i) := Jet.sum hF
  obtain ⟨hfirst,hsecond⟩ :=
    Closing.Barrier.square_test hv hj hAj hBj hFj hb₀ (by rw [hf₀]; exact m.mass_pos ht) hM
  have hc : (∑ i, (m.toBase.dB e (t i) - center e*m.toBase.dY e (t i))*a i) =
      ∑ i, m.toBase.dB e (t i)*a i := by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hfirst,mul_zero,sub_zero]
  rw [hc]
  rw [hf₀,ha₀] at hsecond
  change 0 ≤ _ + _ + 2*D*(∑ i, m.toBase.Y e (t i)) at hsecond
  simp only [Base.S,sum_sub_distrib,sum_add_distrib,neg_mul,sum_neg_distrib,← mul_sum,
    ← sum_mul,mul_comm (t _) (m.toBase.dY e _)] at hsecond ⊢
  linarith only [hsecond]

end Spencer.Legendre.Barrier
