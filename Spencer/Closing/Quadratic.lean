module

public import Spencer.Closing.Signs

@[expose] public section

/-! # Cutoff inequalities on a price segment -/
namespace Spencer.Closing.Signs
open Set Check Global.Bivar

lemma d_pos : 0 < d := by norm_num [d]

private theorem tangent {c m j x y : ℝ} (hj : 0 ≤ j)
    (hs : 0 ≤ (m + 2*j*x)*(y-x)) (hv : 0 ≤ c + m*x + j*x^2) :
    0 ≤ c + m*y + j*y^2 := by
  linarith only [hv,hs,mul_nonneg hj (sq_nonneg (y-x))]

private theorem disc {c m j y : ℝ} (hj : 0 < j) (hd : m^2 ≤ 4*j*c) :
    0 ≤ c + m*y + j*y^2 := by
  apply nonneg_of_mul_nonneg_right _ hj
  linarith only [hd,sq_nonneg (2*j*y+m)]

theorem quad_pos {u v a m j : Form} {x z δ : ℝ} (hj : 0 < j.val x z)
    (hδ : δ ∈ Icc (u.val x z) (v.val x z)) (hc : holds (quad u v a m j) x z) :
    0 ≤ a.val x z + m.val x z * δ + j.val x z * δ^2 := by
  simp [quad,holds,two,four] at hc
  rcases hc with ⟨hs,hv⟩|⟨hs,hv⟩|hd
  · apply tangent hj.le (x:=u.val x z)
    · exact mul_nonneg hs.le (sub_nonneg.mpr hδ.1)
    · linarith only [hv]
  · apply tangent hj.le (x:=v.val x z)
    · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr hδ.2)
      linarith only [hs]
    · linarith only [hv]
  · apply disc hj
    linarith only [hd]

end Spencer.Closing.Signs

namespace Spencer.Closing.Signs
open Set Check Global.Bivar

lemma eval_mid (p : Values Form) (c : Rates Form) (x z δ : ℝ) :
    (A p c).val x z + (M p c).val x z * δ + (J p c).val x z * δ^2 =
    (p.val x z).pay (c.val x z) δ := by
  simp [A,M,L,J,one,Values.val,Values.pay,Rates.val,Rates.eta,Rates.mu]
  ring

lemma mid_pos {role : Role} {p : Values Form} {c : Rates Form} {x z δ : ℝ}
    (hp : 0 < (p.val x z).Y) (hf : 0 < (c.val x z).f)
    (hδ : Region.middle.inside (c.val x z) δ)
    (hc : holds (mid p c role) x z) :
    role.target δ (p.val x z).W ≤ (p.val x z).pay (c.val x z) δ := by
  rw [← eval_mid]
  have hj : 0 < (J p c).val x z := by
    simp only [J,Form.val_mul,val_D]
    exact mul_pos (mul_pos d_pos hf) hp
  have h₁ (h : holds (quad c.u c.v (A p c) (M p c-one) (J p c)) x z) :
      δ ≤ (A p c).val x z + (M p c).val x z * δ + (J p c).val x z * δ^2 := by
    have hl := quad_pos hj (u:=c.u) (v:=c.v) (δ:=δ) hδ h
    simp [one] at hl
    linarith only [hl]
  have h₂ (h : holds (quad c.u c.v (A p c-p.W) (M p c) (J p c)) x z) :
      p.W.val x z ≤ (A p c).val x z + (M p c).val x z * δ + (J p c).val x z * δ^2 := by
    have hl := quad_pos hj (u:=c.u) (v:=c.v) (δ:=δ) hδ h
    rw [Form.val_sub] at hl
    linarith only [hl]
  cases role with
  | fixed => exact h₁ hc
  | tail => exact h₂ hc
  | regular =>
    rw [mid,holds_append,holds_append] at hc
    rcases hc with (h|h)|h
    · exact (min_le_left _ _).trans (h₁ h)
    · exact (min_le_right _ _).trans (h₂ h)
    simp [holds,one,two] at h
    obtain ⟨hl,hr,hv⟩ := h
    rcases le_total δ (p.W.val x z) with hδ|hδ
    · have hh : 0 ≤ (M p c).val x z-1 + 2*(J p c).val x z*p.W.val x z → False := by
        intro h
        linarith only [hl,h]
      have hq := tangent hj.le (mul_nonneg_of_nonpos_of_nonpos (not_le.mp hh).le
        (sub_nonpos.mpr hδ)) (c:=(A p c).val x z) (by linarith only [hv])
      exact (min_le_left _ _).trans (by linarith only [hq])
    · have hq := tangent hj.le (mul_nonneg hr.le (sub_nonneg.mpr hδ))
        (c:=(A p c).val x z-p.W.val x z) (by linarith only [hv])
      change min δ (p.W.val x z) ≤ _
      exact (min_le_right _ _).trans (by linarith only [hq])

end Spencer.Closing.Signs
