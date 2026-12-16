module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 46 through 46 -/

namespace Spencer.Empirical.A269956.Check

def last046 : Slice := ⟨935360,⟨-47249,430222,335153,1536176⟩,⟨-257160,76174,4,540334⟩,⟨-71322,72829,498198,514450⟩,⟨⟨258957,98960,115317,-414317⟩,⟨98960,898320,-64638,874970⟩,⟨115317,-64638,954648,522010⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges046 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank046 : scan 3593 last046 ranges046 3554 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
