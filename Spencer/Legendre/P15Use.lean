module

public import Spencer.Legendre.P15Rank

@[expose] public section

/-! # Application of a common price at all signed margins -/
namespace Spencer.Legendre.P15
open Spencer.Closing hiding Base Barrier center d
open Set Check Global.Bivar

variable {r : Region} {c : Rates Form} {t e δ : ℝ}

lemma Verified.regular (v : Verified r c) (h : Chosen r c (ez e) δ)
    (he : e ∈ Icc (-E) E) (ht : t ∈ Icc a b) :
    min δ (row e t).W ≤ (row e t).pay (c.val 0 (ez e)) δ := by
  have hy := row_pos he ht
  rcases le_or_gt t l with hu|hu
  · have h₁ := left_val t e hu
    rw [← h₁] at hy
    have h₂ := Signs.sound hy (h.on _) (v.left_ok (bounds_left he ⟨ht.1,hu⟩))
    rw [h.uniform,h₁] at h₂
    exact h₂
  · have h₁ := right_val t e hu
    rw [← h₁] at hy
    have h₂ := Signs.sound hy (h.on _) (v.right_ok (bounds_right he ⟨hu.le,ht.2⟩))
    rw [h.uniform,h₁] at h₂
    exact h₂

lemma Verified.boundary (v : Verified r c) (h : Chosen r c (ez e) δ)
    (he : e ∈ Icc (-E) E) :
    δ ≤ (row e a).pay (c.val 0 (ez e)) δ := by
  have hy : 0 < (fixed.vals.val 0 (ez e)).Y := by
    rw [fixed_val]
    exact row_pos he ⟨le_rfl,by norm_num [a,b]⟩
  have h₂ := Signs.sound hy h.ready (v.fixed_ok (bounds_unit he))
  rw [fixed_val] at h₂
  exact h₂

lemma Verified.tail_charge (v : Verified r c) (h : Chosen r c (ez e) δ)
    (he : e ∈ Icc (-E) E) :
    let η := (c.val 0 (ez e)).eta δ
    let μ := (c.val 0 (ez e)).mu δ
    k^2*(1-e^2/2) ≤ (1-η)*(k*b-2)*(1-e^2/2) + (1+d*η)*δ*(1-e^2/2) - μ*e := by
  have hy : 0 < (tail.val 0 (ez e)).Y := by
    rw [tail_val]
    exact base_pos he
  have h₂ := Signs.sound hy h.ready (v.tail_ok (bounds_unit he))
  rw [tail_val] at h₂
  simp only [Role.target,Values.pay] at h₂
  dsimp only
  rw [show Closing.d = d by rfl] at h₂
  linarith only [h₂]

lemma Verified.price (v : Verified r c) (s : Shape)
    (h : Chosen r c (ez e) δ) (he : e ∈ Icc (-E) E) (ht : t ∈ Icc a b) :
    (raw.truncate l).priced a e δ ((c.val 0 (ez e)).eta δ) ((c.val 0 (ez e)).mu δ) t := by
  refine ⟨?_,v.rank s h he ht⟩
  unfold Legendre.Base.T
  split
  next h' =>
    subst t
    exact v.boundary h he
  next => exact v.regular h he ht

theorem of_cover (s : Shape)
    (hc : ∀ z ∈ Icc (0:ℝ) 1, ∀ δ : ℝ, 0 < δ →
      ∃ r c, Verified r c ∧ Chosen r c z δ) :
    (raw.truncate l).priceBounds a b k E := by
  intro e he δ hδ
  obtain ⟨r,c,v,h⟩ := hc _ (ez_range he) δ hδ
  exact ⟨_,h.ready.2.2,_,v.tail_charge h he, fun _ ht => v.price s h he ht⟩

end Spencer.Legendre.P15
