module

public import Spencer.Legendre.P15Bands
public import Spencer.Legendre.P15Use

@[expose] public section

/-! # Coverage of the complete half-line of cutoffs -/
namespace Spencer.Legendre.P15
open Spencer.Closing hiding Base Barrier center d
open Set Global.Bivar

structure Table : Prop where
  shape : Shape
  low : Verified .low rlow
  m0 : Verified .middle rm0
  m1 : Verified .middle rm1
  m2 : Verified .middle rm2
  m3 : Verified .middle rm3
  m4 : Verified .middle rm4
  m5 : Verified .middle rm5
  m6 : Verified .middle rm6
  m7 : Verified .middle rm7
  m8 : Verified .middle rm8
  m9 : Verified .middle rm9
  high : Verified .high rhigh

theorem Table.priceBounds (data : Table) :
    (raw.truncate l).priceBounds a b k E := by
  apply of_cover data.shape
  intro z hz δ hδ
  rcases le_total δ (485/1000) with h|h0
  · exact ⟨_,_,data.low,chosen_low ⟨hδ,h⟩⟩
  rcases le_total δ (554/1000) with h|h1
  · exact ⟨_,_,data.m0,chosen_m0 hz ⟨h0,h⟩⟩
  rcases le_total δ (615/1000) with h|h2
  · exact ⟨_,_,data.m1,chosen_m1 hz ⟨h1,h⟩⟩
  rcases le_total δ (669/1000) with h|h3
  · exact ⟨_,_,data.m2,chosen_m2 hz ⟨h2,h⟩⟩
  rcases le_total δ (718/1000) with h|h4
  · exact ⟨_,_,data.m3,chosen_m3 hz ⟨h3,h⟩⟩
  rcases le_total δ (765/1000) with h|h5
  · exact ⟨_,_,data.m4,chosen_m4 hz ⟨h4,h⟩⟩
  rcases le_total δ (827/1000) with h|h6
  · exact ⟨_,_,data.m5,chosen_m5 hz ⟨h5,h⟩⟩
  rcases le_total δ (931/1000) with h|h7
  · exact ⟨_,_,data.m6,chosen_m6 hz ⟨h6,h⟩⟩
  rcases le_total δ (1110/1000) with h|h8
  · exact ⟨_,_,data.m7,chosen_m7 hz ⟨h7,h⟩⟩
  rcases le_total δ (1320/1000) with h|h9
  · exact ⟨_,_,data.m8,chosen_m8 hz ⟨h8,h⟩⟩
  rcases le_total δ (1630/1000) with h|h10
  · exact ⟨_,_,data.m9,chosen_m9 hz ⟨h9,h⟩⟩
  exact ⟨_,_,data.high,chosen_high hz h10⟩

end Spencer.Legendre.P15
