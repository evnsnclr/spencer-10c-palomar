module

public import Spencer.Legendre.Prices

@[expose] public section

/-! # No interior minimum can meet the strict score bound -/
open Finset Module
noncomputable section
namespace Spencer.Legendre.Barrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι] (m : Barrier)

theorem obstruction {t : ι → ℝ} {u : ℝ}
    (ht : ∀ i, m.a ≤ t i) (hz : m.score t < u)
    (g : E) (b : ι → E)
    (hN : 0 < (finrank ℝ E : ℝ) - 1 - u)
    (hd : d*(1+u) ≤ (finrank ℝ E : ℝ) - 1 - u)
    (hb : ∀ i, ‖b i‖^2 ≤ (finrank ℝ E : ℝ) - 1 - u)
    (hl : ∀ w : E, inner ℝ g w = 0 → (∀ i, t i = m.a → inner ℝ (b i) w = 0) →
      let e := m.avg t
      (∑ i, m.toBase.S e (t i))*‖w‖^2 ≤
        (∑ i, m.toBase.ddY e (t i)*(inner ℝ (b i) w)^2) +
        (∑ i, (m.toBase.dB e (t i) - center e*m.toBase.dY e (t i))*inner ℝ (b i) w)^2 / m.mass t) :
    False := by
  classical
  let D := (finrank ℝ E : ℝ) - 1
  let N := D-u
  let e := m.avg t
  let W := fun i => m.toBase.ddY e (t i)
  let ξ := ∑ i, m.toBase.S e (t i)
  let δ := ξ/N
  have he := m.avg_mem ht
  have hξ : 0 < ξ := sum_pos (fun i _ => m.S_pos e he (t i) (ht i)) univ_nonempty
  have hδ : 0 < δ := div_pos hξ hN
  have hδN : ξ = δ * N := (div_mul_cancel₀ ξ (show N ≠ 0 from hN.ne')).symm
  obtain ⟨η,hη,μ,hp⟩ := m.prices e he δ hδ
  let F := univ.filter fun i => t i = m.a ∨ δ ≤ W i
  have hf (i) : i ∈ F ↔ t i = m.a ∨ δ ≤ W i := by simp [F]
  have hα : 0 ≤ d*η := mul_nonneg (by norm_num [d]) hη.1
  have hcut := Closing.partialRank g b W (fun i => m.toBase.J (t i))
    (fun i => m.toBase.dB e (t i) - center e*m.toBase.dY e (t i))
    F hξ (m.mass_pos ht) hα hb (fun i _ => m.W_pos e he _ (ht i))
    (fun i => (m.J_pos _ (ht i)).le) (le_refl _)
    (fun i hi => (hp _ (ht i)).2 (not_le.mp fun h => hi ((hf i).mpr (.inr h))).le)
    (fun w hw h => hl w hw fun i hi => h i ((hf i).mpr (.inl hi)))
  have hor : (D - d*η - F.card)*δ ≤ ∑ i, if i ∈ F then 0 else W i := by
    apply (mul_le_mul_iff_left₀ (show 0 < N from hN)).mp
    rw [mul_assoc,← hδN]
    exact hcut
  have hlower := m.cap_lt ht hz hd hδ hδN hη.1 (fun i => hp _ (ht i))
  rw [m.cap_eq t δ F hf] at hlower
  change F.card*δ + (∑ i, if i ∈ F then 0 else W i) < (D-d*η)*δ at hlower
  linarith only [hor,hlower]

end Spencer.Legendre.Barrier
