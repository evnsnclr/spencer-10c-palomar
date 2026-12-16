module

public import Spencer.Empirical.CubicIdentity

@[expose] public section

/-! # Projection of the three-moment certificate to arbitrary rows -/
namespace Spencer.Empirical.Cubic.Price
open Set Spencer.Empirical.Trivariate

variable {S : Source} (A : Chart S)

theorem surplus_pos {P : Panel} {bits n m k : ℕ} {M N : Mode} {pieces : ℕ}
    (hp : 0 < pieces) (htab : checked S P bits n m k M N pieces = true)
    {v ξ s : ℝ} (hvξ : scope P (A.coord v) ξ) (hs : s ∈ Icc (0:ℝ) 1)
    (f e w : ℝ) :
    0 < A.surplus v f e w (M.arg ξ s) (A.curv v f e w ξ) (A.curv v f e w (N.arg ξ s))
      (ℓ P (A.coord v) f e w ξ) (μ P (A.coord v) f e w ξ)
      (ν P (A.coord v) f e w ξ) (ω P (A.coord v) f e w ξ) (q P (A.coord v) f ξ) := by
  have hp' : 0 < (pieces:ℝ) := by exact_mod_cast hp
  have hy : s*pieces ∈ Icc (0:ℝ) pieces := ⟨mul_nonneg hs.1 hp'.le,
    by simpa using mul_le_mul_of_nonneg_right hs.2 hp'.le⟩
  obtain ⟨i,hi,hl,hh⟩ := Spencer.Global.Bivar.grid_cover pieces hp _ hy
  have ht := List.all_eq_true.mp htab i (List.mem_range.mpr hi)
  have hc : (rect P i pieces).Holds (A.coord v) ξ s := by
    simp only [rect,Box.Holds,reduced_a,reduced_b]
    push_cast
    exact ⟨hvξ.1,hvξ.2,(div_le_iff₀ hp').mpr hl,(le_div_iff₀ hp').mpr hh⟩
  rw [← identity]
  exact Coeff.positive ht hc f e w

theorem certify {P : Panel} {bits n m k pieces : ℕ} (hq : qgood P) (hp : 0 < pieces)
    (hl : checked S P bits n m k .left .left pieces = true)
    (hr : checked S P bits n m k .right .plain pieces = true) : A.good P := by
  intro v f e w ξ hvξ hf
  have ht := hq (A.coord v) f ξ hvξ hf
  refine ⟨ℓ P (A.coord v) f e w ξ,μ P (A.coord v) f e w ξ,
    ν P (A.coord v) f e w ξ,ω P (A.coord v) f e w ξ,q P (A.coord v) f ξ,ht.1,ht.2.1,ht.2.2,?_⟩
  intro z hz
  constructor
  · intro hle
    obtain ⟨s,hs,hsz⟩ : ∃ s ∈ Icc (0:ℝ) 1, Mode.left.arg ξ s = z := by
      rcases (hz.1.trans hle).eq_or_lt with h₀|h₀
      · exact ⟨0,⟨le_rfl,by norm_num⟩,by simp [Mode.arg,show z=0 by linarith [hz.1]]⟩
      exact ⟨z/ξ,⟨div_nonneg hz.1 h₀.le,(div_le_one h₀).mpr hle⟩,mul_div_cancel₀ _ h₀.ne'⟩
    have h₁ := surplus_pos A hp hl hvξ hs f e w
    rw [hsz] at h₁
    exact h₁
  · intro hle
    obtain ⟨s,hs,hsz⟩ : ∃ s ∈ Icc (0:ℝ) 1, Mode.right.arg ξ s = z := by
      rcases (hle.trans hz.2).eq_or_lt with h₀|h₀
      · exact ⟨0,⟨le_rfl,by norm_num⟩,by simp [Mode.arg,h₀,show z=1 by linarith [hz.2]]⟩
      have hpos := sub_pos.mpr h₀
      refine ⟨(z-ξ)/(1-ξ),⟨div_nonneg (sub_nonneg.mpr hle) hpos.le,
        (div_le_one hpos).mpr (by linarith [hz.2])⟩,?_⟩
      rw [Mode.arg,mul_div_cancel₀ _ hpos.ne']
      ring
    have h₁ := surplus_pos A hp hr hvξ hs f e w
    rw [hsz,arg_plain] at h₁
    exact h₁

end Spencer.Empirical.Cubic.Price
