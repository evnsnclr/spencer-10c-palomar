module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 26 through 26 -/

namespace Spencer.Empirical.A269956.Check

def last026 : Slice := ⟨859143,⟨-81846,473040,690982,2417848⟩,⟨-264166,71027,22,599644⟩,⟨-74786,75976,630949,621025⟩,⟨⟨308044,49312,91827,-745358⟩,⟨49312,941552,-48511,1057972⟩,⟨91827,-48511,955753,535150⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 6250, 7500]⟩⟩
def ranges026 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank026 : scan 2656 last026 ranges026 2578 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
