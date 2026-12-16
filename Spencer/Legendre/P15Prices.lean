module

public import Spencer.Legendre.P15Scans
public import Spencer.Legendre.P15Table

@[expose] public section

/-! # Exact prices and joint first and second variation bounds -/
namespace Spencer.Legendre.P15
open Spencer.Closing hiding Base Barrier center d
open Set

theorem table : Table where
  shape := ⟨left_shape_cover,right_shape_cover⟩
  low := ⟨fixed_low_cover,tail_low_cover,left_low_cover,right_low_cover,rank_low_cover⟩
  m0 := ⟨fixed_m0_cover,tail_m0_cover,left_m0_cover,right_m0_cover,rank_m0_cover⟩
  m1 := ⟨fixed_m1_cover,tail_m1_cover,left_m1_cover,right_m1_cover,rank_m1_cover⟩
  m2 := ⟨fixed_m2_cover,tail_m2_cover,left_m2_cover,right_m2_cover,rank_m2_cover⟩
  m3 := ⟨fixed_m3_cover,tail_m3_cover,left_m3_cover,right_m3_cover,rank_m3_cover⟩
  m4 := ⟨fixed_m4_cover,tail_m4_cover,left_m4_cover,right_m4_cover,rank_m4_cover⟩
  m5 := ⟨fixed_m5_cover,tail_m5_cover,left_m5_cover,right_m5_cover,rank_m5_cover⟩
  m6 := ⟨fixed_m6_cover,tail_m6_cover,left_m6_cover,right_m6_cover,rank_m6_cover⟩
  m7 := ⟨fixed_m7_cover,tail_m7_cover,left_m7_cover,right_m7_cover,rank_m7_cover⟩
  m8 := ⟨fixed_m8_cover,tail_m8_cover,left_m8_cover,right_m8_cover,rank_m8_cover⟩
  m9 := ⟨fixed_m9_cover,tail_m9_cover,left_m9_cover,right_m9_cover,rank_m9_cover⟩
  high := ⟨fixed_high_cover,tail_high_cover,left_high_cover,right_high_cover,rank_high_cover⟩

theorem S_pos (e : ℝ) (he : e ∈ Icc (-E) E) (t : ℝ) (ht : t ∈ Icc a b) :
    0 < (raw.truncate l).S e t := (table.shape.bounds he ht).1

theorem W_pos (e : ℝ) (he : e ∈ Icc (-E) E) (t : ℝ) (ht : t ∈ Icc a b) :
    0 < (raw.truncate l).ddY e t := (table.shape.bounds he ht).2

theorem prices : (raw.truncate l).priceBounds a b k E := table.priceBounds

end Spencer.Legendre.P15
