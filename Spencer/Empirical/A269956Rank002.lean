module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 2 through 2 -/

namespace Spencer.Empirical.A269956.Check

def last002 : Slice := ⟨122605,⟨-142073,520707,2267477,8935545⟩,⟨-235048,28200,10,491199⟩,⟨-67850,49821,46,542661⟩,⟨⟨904691,-20983,-14041,-2605407⟩,⟨-20983,995016,-2970,147889⟩,⟨-14041,-2970,997891,127157⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges002 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank002 : scan 117 last002 ranges002 78 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
