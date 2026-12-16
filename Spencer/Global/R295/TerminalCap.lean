module

public import Spencer.Global.R295.TerminalCore

@[expose] public section

/-! # From a shared one-sided cutoff price to a rank-sensitive barrier -/

open Set
noncomputable section
namespace Spencer.Global.R295.RankMargin

variable (m : RankMargin) {α θ c v y : ℝ}

theorem factor_one (ha : 0 ≤ α) : 1 ≤ priceFactor α := by
  unfold priceFactor
  exact le_add_of_nonneg_right (mul_nonneg ha (by norm_num))

theorem side_prices (hθ : 0 < θ) : ∃ α ∈ Icc (0:ℝ) 1,
    ∀ t, m.a ≤ t → min θ (m.ddphi t) ≤
      (1 - α) * m.psi t + priceFactor α * θ * m.phi t := by
  obtain ⟨α,hα,hk,hp⟩ := m.prices θ hθ
  refine ⟨α,hα,?_⟩
  intro t ht
  by_cases hu : t ≤ m.b
  · simp only [psi, ddphi, dphi, phi, if_pos hu]
    exact hp t ⟨ht,hu⟩
  · simp only [psi, ddphi, dphi, phi, if_neg hu, tail_psi, tail'']
    have hu' := mul_le_mul_of_nonneg_left (not_le.mp hu).le m.k_pos.le
    have hku : m.k ^ 2 ≤ (1 - α) * (m.k * t - 2) + priceFactor α * θ := by
      refine hk.trans ?_
      gcongr
      exact sub_nonneg.mpr hα.2
    refine (min_le_right _ _).trans ?_
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hku (m.tail_pos t).le

theorem subadd_min {u w : ℝ} (hθ : 0 ≤ θ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    min θ (u + w) ≤ min θ u + min θ w := by
  rcases le_total θ u with h | h
  · rw [min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_right hw))]
    exact le_add_of_nonneg_right (le_min hθ hw)
  · rw [min_eq_right h]
    rcases le_total θ w with h' | h'
    · rw [min_eq_left h', min_eq_left (h'.trans (le_add_of_nonneg_left hu))]
      exact le_add_of_nonneg_left hu
    · rw [min_eq_right h']
      exact min_le_right _ _

theorem cap (hv : 0 < v) (hθ : 0 < θ) (c : ℝ) :
    ∃ α κ : ℝ, 0 ≤ α ∧ 0 < κ ∧ ∀ y, m.OK c v y → ∀ T : ℝ, T ≤ θ →
      (¬(m.P c v y = 1) → T ≤ max 0 (m.W c v y)) →
      T ≤ (1 - α) * (2 * m.D c v y) + (v + α * (v * (1/0.295 - 1))) * θ +
        κ * m.F c v y := by
  have hv2 : 0 < v ^ 2 := by positivity
  obtain ⟨α,hα,hside⟩ := m.side_prices (mul_pos hθ hv2)
  have hu := factor_one hα.1
  have hu' := zero_lt_one.trans_le hu
  refine ⟨α,priceFactor α * θ * v,hα.1,by positivity,?_⟩
  intro y hy T hT hTW
  let l := (c - y) / √v
  let r := (c + y) / √v
  have hl : m.a ≤ l := hy.1
  have hr : m.a ≤ r := hy.2.1
  have h₁ := m.phi_convex hl
  have h₂ := m.phi_convex hr
  have htotal : T * v^2 ≤ (1-α) * (m.psi l + m.psi r) +
      priceFactor α * (θ * v^2) * m.P c v y := by
    by_cases hf : m.P c v y = 1
    · rw [hf,mul_one]
      refine (mul_le_mul_of_nonneg_right hT hv2.le).trans ?_
      refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr hα.2)
        (add_pos (m.phi_psi_pos hl) (m.phi_psi_pos hr)).le) ?_
      exact le_mul_of_one_le_left (mul_pos hθ hv2).le hu
    have hmax : 0 ≤ m.W c v y := div_nonneg (add_nonneg h₁ h₂) hv2.le
    have hW := hTW hf
    rw [max_eq_right hmax] at hW
    have hw : T * v^2 ≤ m.ddphi l + m.ddphi r := (le_div_iff₀ hv2).mp hW
    refine (le_min (mul_le_mul_of_nonneg_right hT hv2.le) hw).trans ?_
    refine (subadd_min (mul_pos hθ hv2).le h₁ h₂).trans ?_
    have hsum := add_le_add (hside l hl) (hside r hr)
    change _ ≤ (1-α) * (m.psi l + m.psi r) +
      priceFactor α * (θ * v^2) * (m.phi l + m.phi r)
    linarith only [hsum]
  refine (le_div_iff₀ hv2).mpr htotal |>.trans_eq ?_
  unfold F D priceFactor l r
  field_simp
  ring

end Spencer.Global.R295.RankMargin
