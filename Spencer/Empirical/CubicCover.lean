module

public import Spencer.Empirical.CubicCertificate

@[expose] public section

/-! # Assembling neighboring rectangles without consistency on the boundary -/
namespace Spencer.Empirical.Cubic.Price.Chart
open Set

variable {S : Source} (A : Chart S)

def covered (grid : ℕ) (a b c d : ℤ) : Prop :=
  ∀ v f e m ξ : ℝ, A.coord v ∈ Icc ((a:ℝ)/grid) ((b:ℝ)/grid) →
    ξ ∈ Icc ((c:ℝ)/grid) ((d:ℝ)/grid) → f ∈ Icc (-0.2:ℝ) 0.8 →
    ∃ ℓ μ ν ω q : ℝ, 0 ≤ q ∧ q ≤ 4 ∧ (ξ = 1 → 0.22 ≤ q) ∧
    ∀ z ∈ Icc (0:ℝ) 1,
      let t := A.curv v f e m ξ
      let W := A.curv v f e m z
      (z ≤ ξ → 0 < A.surplus v f e m z t W ℓ μ ν ω q) ∧
      (ξ ≤ z → 0 < A.surplus v f e m z t t ℓ μ ν ω q)

variable {A} {grid : ℕ}

theorem leaf {P : Panel} (hp : A.good P) : A.covered P.grid P.a P.b P.e P.f :=
  fun v f e m ξ hu hξ hf => hp v f e m ξ ⟨hu,hξ⟩ hf

theorem clip {P : Panel} {a b : ℤ} (hp : A.good P)
    (h : P.a ≤ a ∧ b ≤ P.b) : A.covered P.grid a b P.e P.f := by
  intro v f e m ξ hu hξ hf
  apply hp v f e m ξ _ hf
  refine ⟨⟨le_trans ?_ hu.1,le_trans hu.2 ?_⟩,hξ⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h.1) (by positivity)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h.2) (by positivity)

theorem split_u {a b c d x : ℤ}
    (hl : A.covered grid a x c d) (hr : A.covered grid x b c d) :
    A.covered grid a b c d := by
  intro v f e m ξ hu hξ hf
  rcases le_total (A.coord v) ((x:ℝ)/grid) with hx|hx
  · exact hl v f e m ξ ⟨hu.1,hx⟩ hξ hf
  · exact hr v f e m ξ ⟨hx,hu.2⟩ hξ hf

theorem split_ξ {a b c d x : ℤ}
    (hl : A.covered grid a b c x) (hr : A.covered grid a b x d) :
    A.covered grid a b c d := by
  intro v f e m ξ hu hξ hf
  rcases le_total ξ ((x:ℝ)/grid) with hx|hx
  · exact hl v f e m ξ hu ⟨hξ.1,hx⟩ hf
  · exact hr v f e m ξ hu ⟨hx,hξ.2⟩ hf

theorem finish (h : A.covered grid 0 grid 0 grid) (hg : 0 < grid) : A.prices := by
  intro v hv f hf e m ξ hξ
  apply h v f e m ξ _ _ hf
  · have hn : (grid:ℝ) ≠ 0 := by positivity
    simp only [Int.cast_zero, Int.cast_natCast, zero_div, div_self hn]
    exact ⟨div_nonneg (sub_nonneg.mpr hv.1) A.pos_delta.le,
      (div_le_one A.pos_delta).mpr (by linarith only [A.hr,hv.2])⟩
  · simpa [show (grid:ℝ) ≠ 0 by positivity] using hξ

end Spencer.Empirical.Cubic.Price.Chart
