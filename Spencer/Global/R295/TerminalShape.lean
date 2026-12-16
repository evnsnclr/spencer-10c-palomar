module

public import Spencer.Global.R295.TerminalTail

@[expose] public section

/-!
# Global estimates and upper supports for the margin function
-/

open Set Filter Topology
noncomputable section
namespace Spencer.Global.R295.RankMargin
open Margin

variable (m : RankMargin)

theorem phi_at {t : ℝ} (ht : t ≤ m.b) : m.phi t = m.p t := if_pos ht

theorem phi_start : 1 < m.phi m.a := (m.phi_at m.a_b.le).symm ▸ m.start

theorem phi_mid : 0.65 < m.phi m.rule.cutoff := (m.phi_at m.mid_b.le).symm ▸ m.mid

theorem phi_pos {t : ℝ} (ht : m.a ≤ t) : 0 < m.phi t := by
  by_cases hu : t ≤ m.b
  · rw [m.phi_at hu]
    exact m.pb_pos.trans_le (m.anti_p ⟨ht, hu⟩ ⟨m.a_b.le, le_rfl⟩ hu)
  · rw [phi, if_neg hu]
    exact m.tail_pos t

theorem phi_anti : AntitoneOn m.phi (Ici m.a) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ m.b
  · rw [m.phi_at hyb, m.phi_at (hxy.trans hyb)]
    exact m.anti_p ⟨hx, hxy.trans hyb⟩ ⟨hy, hyb⟩ hxy
  rw [phi, if_neg hyb]
  have hby := (not_le.mp hyb).le
  by_cases hxb : x ≤ m.b
  · rw [m.phi_at hxb]
    calc
      m.tail y ≤ m.tail m.b := m.anti_tail (mem_Ici.mpr le_rfl) (mem_Ici.mpr hby) hby
      _ = m.p m.b := m.tail_at
      _ ≤ m.p x := m.anti_p ⟨hx, hxb⟩ ⟨m.a_b.le, le_rfl⟩ hxb
  · rw [phi, if_neg hxb]
    exact m.anti_tail (mem_Ici.mpr (not_le.mp hxb).le) (mem_Ici.mpr hby) hxy

theorem phi_psi_pos {t : ℝ} (ht : m.a ≤ t) : 0 < m.psi t := by
  by_cases hu : t ≤ m.b
  · simp only [psi, dphi, phi, if_pos hu]
    exact m.psi_pos t ⟨ht, hu⟩
  · simp only [psi, dphi, phi, if_neg hu, tail_psi]
    have h := m.kb.trans_le (mul_le_mul_of_nonneg_left (not_le.mp hu).le m.k_pos.le)
    exact mul_pos (sub_pos.mpr h) (m.tail_pos t)

theorem phi_convex {t : ℝ} (ht : m.a ≤ t) : 0 ≤ m.ddphi t := by
  by_cases hu : t ≤ m.b
  · rw [ddphi, if_pos hu]
    exact m.convex t ⟨ht, hu⟩
  · rw [ddphi, if_neg hu]
    exact (m.tail''_pos t).le

theorem phi_majorizes {t : ℝ} (ht : m.rule.cutoff ≤ t) : Real.exp (-m.rule.envelope t) ≤ m.phi t := by
  by_cases hu : t ≤ m.b
  · rw [m.phi_at hu]
    exact m.majorizes t ⟨ht, hu⟩
  have hQ := m.rate t (not_le.mp hu).le
  refine (Real.exp_le_exp.mpr hQ).trans ?_
  rw [Real.exp_add, phi, if_neg hu, tail]
  exact mul_le_mul_of_nonneg_right (m.majorizes m.b ⟨m.mid_b.le, le_rfl⟩) (Real.exp_pos _).le

open SignType in
theorem majorant_at_join : ∀ᶠ t in 𝓝 m.b, m.phi t ≤ m.p t := by
  have hd : deriv (fun t => m.p t - m.tail t) m.b > 0 := by
    rw [((m.dp m.b).fun_sub (m.d_tail m.b)).deriv, m.tail'_at]
    exact sub_pos.mpr m.join
  have hz : m.p m.b - m.tail m.b = 0 := by rw [m.tail_at, sub_self]
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz] with t ht
  by_cases h : t ≤ m.b
  · exact (m.phi_at h).le
  rw [phi, if_neg h]
  have hs : sign (m.p t - m.tail t) = 1 := ht.trans (sign_pos (sub_pos.mpr (not_le.mp h)))
  exact (sub_pos.mp (sign_eq_one_iff.mp hs)).le

/-- A globally smooth upper support near each point.
Its value and its first two derivatives give the selected data. -/
theorem upper_support (x : ℝ) :
    ∃ g g' : ℝ → ℝ, g x = m.phi x ∧ g' x = m.dphi x ∧
      (∀ᶠ t in 𝓝 x, m.phi t ≤ g t) ∧ (∀ t, HasDerivAt g (g' t) t) ∧
      HasDerivAt g' (m.ddphi x) x := by
  by_cases h : x ≤ m.b
  · refine ⟨m.p, m.p', (m.phi_at h).symm, (if_pos h).symm, ?_, m.dp, ?_⟩
    · rcases h.eq_or_lt with he | hl
      · subst x
        exact m.majorant_at_join
      · filter_upwards [gt_mem_nhds hl] with t ht
        exact (m.phi_at (le_of_lt ht)).le
    · rw [ddphi, if_pos h]
      exact m.ddp x
  · refine ⟨m.tail, m.tail', (if_neg h).symm, (if_neg h).symm, ?_, m.d_tail, ?_⟩
    · filter_upwards [lt_mem_nhds (not_le.mp h)] with t ht
      rw [phi, if_neg (not_le.mpr ht)]
    · rw [ddphi, if_neg h]
      exact m.dd_tail x

end Spencer.Global.R295.RankMargin
