module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 65 through 65 -/

namespace Spencer.Empirical.A269956.Check

def last065 : Slice := ⟨784855,⟨-10807,397872,64594,1138303⟩,⟨-233150,77358,22,462452⟩,⟨-61101,45849,365255,264135⟩,⟨⟨373662,143237,112747,-362311⟩,⟨143237,879901,-55225,747866⟩,⟨112747,-55225,969781,199724⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[2500, 5000, 7500],[5000],[5000]⟩⟩
def ranges065 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank065 : scan 4687 last065 ranges065 4531 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
