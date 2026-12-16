module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 15 through 15 -/

namespace Spencer.Empirical.A269956.Check

def last015 : Slice := ⟨578391,⟨-129184,524087,1526180,4627225⟩,⟨-254716,33166,46,391802⟩,⟨-77071,48739,633238,374845⟩,⟨⟨475961,-39663,-58156,-1461561⟩,⟨-39663,972788,900,631115⟩,⟨-58156,900,989670,618359⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[2500, 5000],[2500, 5000],[5000],[5000],[2500, 5000, 7500],[2500, 5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges015 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank015 : scan 1250 last015 ranges015 1093 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
