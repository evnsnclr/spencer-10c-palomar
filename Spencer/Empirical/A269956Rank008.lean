module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 8 through 8 -/

namespace Spencer.Empirical.A269956.Check

def last008 : Slice := ⟨331222,⟨-137465,500356,2087686,6744383⟩,⟨-241947,31051,46,471551⟩,⟨-67770,51753,761,478562⟩,⟨⟨706189,-39805,-49518,-2106815⟩,⟨-39805,987613,-4798,-49420⟩,⟨-49518,-4798,991119,350469⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges008 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank008 : scan 468 last008 ranges008 390 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
