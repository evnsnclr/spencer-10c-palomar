module

public import Spencer.Global.R295.TerminalCore
public import Spencer.Global.MarginJet

@[expose] public section

/-! # Local upper supports and exact second variations of the margin cost -/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.R295.RankMargin

variable {v h : ℝ} {z : ℝ → ℝ}

variable (m : RankMargin)

theorem one_sided (hz : Jet z 0 h) (h0 : z 0 = v) (hv : 0 < v) (u r : ℝ) :
    ∃ (g : ℝ → ℝ) (p : ℝ), g 0 = m.phi (u / √v) / v ∧
      (∀ᶠ t in 𝓝 0, m.phi ((u + t * r) / √(z t)) / z t ≤ g t) ∧
      Jet g p (m.psi (u / √v) / (2 * v ^ 2) * h + m.ddphi (u / √v) / v ^ 2 * r ^ 2) := by
  let q := fun t => (u + t * r) / √(z t)
  have hq : Jet q (r / √v) (- (u / √v) * h / (2 * v)) := MarginData.arg_jet hz h0 hv u r
  have hq0 : q 0 = u / √v := by simp [q, h0]
  obtain ⟨g, g', he, he', hs, hd, hd'⟩ := m.upper_support (q 0)
  have hjet := (hq.comp (Eventually.of_forall hd) hd').mul (hz.inv (by rw [h0]; exact hv.ne'))
  refine ⟨fun t => g (q t) * (z t)⁻¹, _, ?_, ?_, hjet.congr rfl ?_⟩
  · change g (q 0) * (z 0)⁻¹ = _
    rw [he, hq0, h0, ← div_eq_mul_inv]
  · have hpos : ∀ᶠ t in 𝓝 0, 0 < z t := hz.continuous.eventually (lt_mem_nhds (h0.symm ▸ hv))
    filter_upwards [hq.continuous.eventually hs, hpos] with t ht ht'
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ht ht'.le
  · rw [he, he']
    simp only [hq0, h0, div_pow, Real.sq_sqrt hv.le, psi]
    ring

theorem supports (c y : ℝ) (hv : 0 < v) : Supports (m.F c) v y (m.D c v y) (m.W c v y) := by
  intro u r s h0 hu
  obtain ⟨g,p,ge,gs,gj⟩ := m.one_sided hu h0 hv (c - y) (-r)
  obtain ⟨k,q,ke,ks,kj⟩ := m.one_sided hu h0 hv (c + y) r
  refine ⟨fun t => g t + k t - 1, _, ?_, ?_, ((gj.add kj).sub (Jet.const 1)).congr rfl ?_⟩
  · change g 0 + k 0 - 1 = _
    rw [ge, ke, F, P, ← add_div]
  · filter_upwards [gs,ks] with t hg hk
    rw [F, P, add_div, show c - (y + t * r) = c - y + t * -r by ring, ← add_assoc c y]
    exact sub_le_sub (add_le_add hg hk) le_rfl
  · unfold D W
    ring

end Spencer.Global.R295.RankMargin
