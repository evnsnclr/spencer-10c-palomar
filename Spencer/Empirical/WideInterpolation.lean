module

public import Spencer.Empirical.WideShape

@[expose] public section

/-! # Extending a matrix certificate from the eight corners of a moment box -/
open Finset Set
namespace Spencer.Empirical.Wide

private theorem weighted_square {a k W₁ W₂ H₁ H₂ t : ℝ} {y c : Fin 3 → ℝ}
    (ha : 0 ≤ a) (ht : t ∈ Icc (0:ℝ) 1)
    (hl : a*(∑ i, (y i-c i*H₁)^2) < k*W₁) (hr : a*(∑ i, (y i-c i*H₂)^2) < k*W₂) :
    a*(∑ i, (y i-c i*((1-t)*H₁+t*H₂))^2) < k*((1-t)*W₁+t*W₂) := by
  have h1 := sub_nonneg.mpr ht.2
  have h2 := ht.1
  have hmid :
      a*(∑ i, (y i-c i*((1-t)*H₁+t*H₂))^2) ≤
        (1-t)*(a*(∑ i, (y i-c i*H₁)^2)) +
        t*(a*(∑ i, (y i-c i*H₂)^2)) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sub_nonneg]
    calc
      0 ≤ a*(1-t)*t*(c i*(H₂-H₁))^2 :=
        mul_nonneg (mul_nonneg (mul_nonneg ha h1) h2) (sq_nonneg _)
      _ = _ := by ring
  have hstrict : (1-t)*(a*(∑ i, (y i-c i*H₁)^2)) +
      t*(a*(∑ i, (y i-c i*H₂)^2)) <
      (1-t)*(k*W₁)+t*(k*W₂) := by
    rcases h2.eq_or_lt with ht0|ht0
    · subst t
      simpa using hl
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hl.le h1)
      (mul_lt_mul_of_pos_left hr ht0)
  exact (hmid.trans_lt hstrict).trans_eq (by ring)

private theorem mix_coeff {a b x : ℝ} (hx : x ∈ Icc a b) :
    ∃ t ∈ Icc (0:ℝ) 1, (1-t)*a+t*b=x := by
  rcases (hx.1.trans hx.2).eq_or_lt with he|he
  · exact ⟨0,by simp,by linarith only [hx.1,hx.2,he]⟩
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr he.le),
    (div_le_one (sub_pos.mpr he)).mpr (by linarith only [hx.2])⟩,?_⟩
  have hp := sub_pos.mpr he
  field_simp
  ring

variable {lo r v z τ : ℝ} {hz hzz gz gzz jz jzz pz pzz : ℝ → ℝ → ℝ}
  {X : Fin 3 → Fin 3 → ℝ} {Y : Fin 3 → ℝ}

local notation "test" => rankAt lo r hz hzz gz gzz jz jzz pz pzz v z τ X Y

theorem rankAt.mix {f₁ e₁ m₁ f₂ e₂ m₂ t : ℝ}
    (hl : test f₁ e₁ m₁) (hr : test f₂ e₂ m₂)
    (ha : 0 ≤ 2 * progress lo r v * z) (ht : t ∈ Icc (0:ℝ) 1) :
    test ((1-t)*f₁+t*f₂) ((1-t)*e₁+t*e₂) ((1-t)*m₁+t*m₂) := by
  let W := curv lo r hz hzz gz gzz jz jzz pz pzz v
  let H := grad lo r hz gz jz pz v
  have hW : W ((1-t)*f₁+t*f₂) ((1-t)*e₁+t*e₂) ((1-t)*m₁+t*m₂) z =
      (1-t)*W f₁ e₁ m₁ z + t*W f₂ e₂ m₂ z := by unfold W curv; ring
  have hH : H ((1-t)*f₁+t*f₂) ((1-t)*e₁+t*e₂) ((1-t)*m₁+t*m₂) z =
      (1-t)*H f₁ e₁ m₁ z + t*H f₂ e₂ m₂ z := by unfold H grad; ring
  unfold W at hW
  unfold H at hH
  simp only [rankAt,hW,hH]
  exact weighted_square ha ht hl hr

theorem rankAt.pos {f e m : ℝ} (h : test f e m)
    (ha : 0 ≤ 2 * progress lo r v * z) (hx : loss X ≤ τ) :
    0 < curv lo r hz hzz gz gzz jz jzz pz pzz v f e m z := by
  unfold rankAt at h
  dsimp only at h
  have hp := (mul_nonneg ha (sum_nonneg fun _ _ => sq_nonneg _)).trans_lt h
  exact pos_of_mul_pos_right hp (sub_nonneg.mpr hx)

theorem rankAt.box {f e m f₀ f₁ e₀ e₁ m₀ m₁ : ℝ}
    (ha : 0 ≤ 2 * progress lo r v * z)
    (hf : f ∈ Icc f₀ f₁) (he : e ∈ Icc e₀ e₁) (hm : m ∈ Icc m₀ m₁)
    (h : ∀ F ∈ ({f₀,f₁} : Set ℝ), ∀ E ∈ ({e₀,e₁} : Set ℝ), ∀ M ∈ ({m₀,m₁} : Set ℝ),
      test F E M) : test f e m := by
  obtain ⟨tf,htf,hf'⟩ := mix_coeff hf
  obtain ⟨te,hte,he'⟩ := mix_coeff he
  obtain ⟨tm,htm,hm'⟩ := mix_coeff hm
  have hs (t x : ℝ) : (1-t)*x+t*x=x := by ring
  have hs₁ (F) (hF : F ∈ ({f₀,f₁} : Set ℝ)) (E) (hE : E ∈ ({e₀,e₁} : Set ℝ)) : test F E m := by
    simpa only [hs,hm'] using
      (h F hF E hE m₀ (by simp)).mix (h F hF E hE m₁ (by simp)) ha htm
  have hs₂ (F) (hF : F ∈ ({f₀,f₁} : Set ℝ)) : test F e m := by
    simpa only [hs,he'] using (hs₁ F hF e₀ (by simp)).mix (hs₁ F hF e₁ (by simp)) ha hte
  simpa only [hs,hf'] using (hs₂ f₀ (by simp)).mix (hs₂ f₁ (by simp)) ha htf

end Spencer.Empirical.Wide
