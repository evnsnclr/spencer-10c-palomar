module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 35 through 35 -/

namespace Spencer.Empirical.A269956.Check

def last035 : Slice := ⟨924498,⟨-62962,446461,481865,1843260⟩,⟨-262274,74897,46,573209⟩,⟨-73015,77277,554273,586767⟩,⟨⟨284662,75780,104945,-575034⟩,⟨75780,913266,-61671,950518⟩,⟨104945,-61671,951961,574467⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges035 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank035 : scan 3164 last035 ranges035 3125 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
