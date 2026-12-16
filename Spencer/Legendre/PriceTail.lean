module

public import Spencer.Legendre.Outside

@[expose] public section

/-!
# Extension of the scalar price bounds to the exponential tail

All compact corrections vanish there. Centering therefore removes the
rank-one correction exactly. The remaining inequality follows from the
price condition at the join and the increase of the drift ratio.
-/

open Set
noncomputable section
namespace Spencer.Legendre
open Spencer.Closing (cutoff)
open Global.R295 (VertexRule)

namespace Base
variable {m : Base} {b l k e t : ℝ}

lemma S_above (m : Base) (e : ℝ) (ht : b < t) (hl : l < t) :
    (m.extend b l k).S e t = (k*t-2)*m.outside b k t*(1-e^2/2) := by
  simp only [S,Y,YF,dY,extend,truncate,cutoff,if_neg (not_le.mpr ht),if_neg (not_le.mpr hl)]
  ring

lemma W_above (m : Base) (e : ℝ) (ht : b < t) (hl : l < t) :
    (m.extend b l k).ddY e t = k^2*m.outside b k t*(1-e^2/2) := by
  simp only [ddY,extend,truncate,cutoff,if_neg (not_le.mpr ht),if_neg (not_le.mpr hl)]
  ring

lemma B_above (m : Base) (e : ℝ) (ht : b < t) (hl : l < t) :
    (m.extend b l k).B e t = -m.outside b k t*e := by
  simp only [B,BF,extend,truncate,cutoff,if_neg (not_le.mpr ht),if_neg (not_le.mpr hl)]
  ring

lemma rank_above (m : Base) (ht : b < t) (hl : l < t) (he : 0 < 1-e^2/2) :
    (m.extend b l k).dB e t - center e * (m.extend b l k).dY e t = 0 := by
  simp only [center,dB,dY,extend,truncate,cutoff,if_neg (not_le.mpr ht),
    if_neg (not_le.mpr hl),zero_sub]
  have hn : 2-e^2 ≠ 0 := by linarith
  field_simp
  ring

end Base

namespace Compact
variable {m : Base} {a b l k E : ℝ} {rule : VertexRule} (c : Compact m a b l k E rule)
include c

lemma factor_pos {e : ℝ} (he : e ∈ Icc (-E) E) : 0 < 1-e^2/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2),
    c.E_pos,c.E_small,mul_pos c.E_pos (sub_pos.mpr c.E_small)]

lemma drift_pos (e : ℝ) (he : e ∈ Icc (-E) E) (t : ℝ) (ht : a ≤ t) :
    0 < (m.extend b l k).S e t := by
  rcases le_or_gt t b with hb|hb
  · simpa only [Base.S,Base.dY,Base.Y,Base.YF,Base.extend,Base.truncate,if_pos hb] using
      c.S_pos e he t ⟨ht,hb⟩
  rw [m.S_above e hb (c.l_b.trans hb)]
  exact mul_pos (mul_pos (sub_pos.mpr (c.kb.trans (mul_lt_mul_of_pos_left hb c.k_pos)))
    (c.outside_pos t)) (c.factor_pos he)

lemma curvature_pos (e : ℝ) (he : e ∈ Icc (-E) E) (t : ℝ) (ht : a ≤ t) :
    0 < (m.extend b l k).ddY e t := by
  rcases le_or_gt t b with hb|hb
  · simpa only [Base.ddY,Base.extend,Base.truncate,if_pos hb] using c.W_pos e he t ⟨ht,hb⟩
  rw [m.W_above e hb (c.l_b.trans hb)]
  exact mul_pos (mul_pos (pow_pos c.k_pos _) (c.outside_pos t)) (c.factor_pos he)

lemma positiveJ (t : ℝ) (ht : a ≤ t) : 0 < (m.extend b l k).J t := by
  rcases le_or_gt t l with h|h
  · simpa only [Base.J,Base.extend,Base.truncate,cutoff,if_pos h,if_pos (h.trans c.l_b.le)]
      using c.J_pos t ⟨ht,h⟩
  · unfold Base.J
    have hj : (m.extend b l k).j t = 0 := if_neg (not_le.mpr h)
    rw [hj,add_zero]
    exact c.positive _ ht

lemma price_above {e δ η μ t : ℝ} (he : e ∈ Icc (-E) E) (hη : η ∈ Icc (0:ℝ) 1)
    (ht : b < t)
    (h : k^2*(1-e^2/2) ≤ (1-η)*(k*b-2)*(1-e^2/2) +
      (1+d*η)*δ*(1-e^2/2) - μ*e) : (m.extend b l k).priced a e δ η μ t := by
  have hl := c.l_b.trans ht
  have hx := c.factor_pos he
  have hp := c.outside_pos t
  have ha := c.a_b.trans ht
  constructor
  · rw [Base.T,if_neg ha.ne',m.S_above e ht hl,m.Y_above e ht hl,m.B_above e ht hl]
    refine (min_le_right _ _).trans ?_
    rw [m.W_above e ht hl]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left ht.le c.k_pos.le) 2)
      (sub_nonneg.mpr hη.2)) hx.le
    have h₁ := mul_le_mul_of_nonneg_left h hp.le
    have h₂ := mul_le_mul_of_nonneg_left hh hp.le
    linarith only [h₁,h₂]
  · intro _
    rw [m.rank_above ht hl hx,zero_pow (by decide : 2 ≠ 0),mul_zero]
    have hd : 0 ≤ d := by norm_num [d]
    exact mul_nonneg (mul_nonneg (mul_nonneg hd hη.1)
      (c.curvature_pos e he t ha.le).le) (c.positiveJ t ha.le).le

lemma priced (e : ℝ) (he : e ∈ Icc (-E) E) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η ∈ Icc (0:ℝ) 1, ∃ μ : ℝ, ∀ t, a ≤ t → (m.extend b l k).priced a e δ η μ t := by
  obtain ⟨η,hη,μ,htail,hcore⟩ := c.prices e he δ hδ
  refine ⟨η,hη,μ,fun t ht => ?_⟩
  rcases le_or_gt t b with hb | hb
  · simpa only [Base.priced,Base.T,Base.S,Base.ddY,Base.dY,Base.Y,Base.YF,Base.B,Base.BF,Base.dB,Base.J,
      Base.extend,Base.truncate,if_pos hb] using hcore t ⟨ht,hb⟩
  · exact c.price_above he hη hb htail

end Compact
end Spencer.Legendre
