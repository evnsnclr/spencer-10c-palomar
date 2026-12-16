module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 27 through 27 -/

namespace Spencer.Empirical.A269956.Check

def last027 : Slice := ⟨871071,⟨-79297,468874,659022,2321622⟩,⟨-264158,71910,22,597637⟩,⟨-74509,76625,619218,620154⟩,⟨⟨303933,54550,96774,-712846⟩,⟨54550,937964,-50302,1045969⟩,⟨96774,-50302,954684,543766⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 6250, 7500]⟩⟩
def ranges027 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank027 : scan 2734 last027 ranges027 2656 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
