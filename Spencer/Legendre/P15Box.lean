module

public import Spencer.Legendre.P15RowsEval
public import Spencer.Legendre.P15Shape
public import Spencer.Closing.Price
public import Spencer.Closing.Cover

@[expose] public section

/-! # Domains and joint shape control on the two intervals -/
namespace Spencer.Legendre.P15
open Spencer.Closing hiding Base Barrier center d
open Set Global.Bivar Check

lemma ez_range {e : ℝ} (he : e ∈ Icc (-E) E) : ez e ∈ Icc (0:ℝ) 1 := by
  norm_num [ez,E,Set.mem_Icc] at *
  constructor <;> linarith

lemma base_pos {e : ℝ} (he : e ∈ Icc (-E) E) : 0 < 1-e^2/2 := by
  norm_num [E,Set.mem_Icc] at he
  nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr he.1)]

lemma bounds_unit {e : ℝ} (he : e ∈ Icc (-E) E) : unitRect.has 0 (ez e) := by
  simpa [unitRect,Rect.has] using ez_range he

lemma bounds_left {t e : ℝ} (he : e ∈ Icc (-E) E) (ht : t ∈ Icc a l) :
    leftRect.has (pc t) (ez e) := by
  refine ⟨?_,by simpa [leftRect] using ez_range he⟩
  norm_num [leftRect,pc,a,b,l,Set.mem_Icc] at *
  constructor <;> linarith

lemma bounds_right {t e : ℝ} (he : e ∈ Icc (-E) E) (ht : t ∈ Icc l b) :
    rightRect.has (pc t) (ez e) := by
  refine ⟨?_,by simpa [rightRect] using ez_range he⟩
  norm_num [rightRect,pc,a,b,l,Set.mem_Icc] at *
  constructor <;> linarith

lemma row_pos {t e : ℝ} (he : e ∈ Icc (-E) E) (ht : t ∈ Icc a b) :
    0 < (row e t).Y := by
  rcases le_or_gt t l with hu|hu
  · change 0 < (raw.truncate l).Y e t
    simpa only [Legendre.Base.Y,Legendre.Base.YF,Legendre.Base.truncate,cutoff,if_pos hu] using Y_pos e he t ⟨ht.1,hu⟩
  · rw [← right_val t e hu]
    change 0 < (p₀*base).val (pc t) (ez e)
    rw [Form.val_mul,p₀_val,base_val]
    exact mul_pos (p_pos t ht) (base_pos he)

lemma charge_pos {t : ℝ} (ht : t ∈ Icc a b) : 0 < (raw.truncate l).J t := by
  rcases le_or_gt t l with hu|hu
  · simpa only [Legendre.Base.J,Legendre.Base.truncate,cutoff,if_pos hu] using J_pos t ⟨ht.1,hu⟩
  · simpa only [Legendre.Base.J,Legendre.Base.truncate,cutoff,if_neg (not_le.mpr hu),add_zero,raw] using p_pos t ht

structure Shape : Prop where
  low : Covers leftShape leftRect
  high : Covers rightShape rightRect

lemma Shape.bounds (s : Shape) {e t : ℝ} (he : e ∈ Icc (-E) E) (ht : t ∈ Icc a b) :
    0 < (row e t).S ∧ 0 < (row e t).W := by
  rcases le_or_gt t l with h|h
  · rw [← left_val _ _ h]
    simpa [leftShape,holds,Values.val] using s.low (bounds_left he ⟨ht.1,h⟩)
  · rw [← right_val _ _ h]
    simpa [rightShape,holds,Values.val] using s.high (bounds_right he ⟨h.le,ht.2⟩)

structure Verified (r : Region) (c : Rates Form) : Prop where
  fixed_ok : Covers (Signs.claim fixed.vals c .fixed r) unitRect
  tail_ok : Covers (Signs.claim tail c .tail r) unitRect
  left_ok : Covers (Signs.claim left.vals c .regular r) leftRect
  right_ok : Covers (Signs.claim right c .regular r) rightRect
  rank_ok : Covers (Signs.rank left.vals.W left.R left.H c r) leftRect

end Spencer.Legendre.P15
