module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 6 through 6 -/

namespace Spencer.Empirical.A269956.Check

def last006 : Slice := ⟨237801,⟨-138337,502529,2195224,7814405⟩,⟨-238850,29902,46,481519⟩,⟨-65948,52679,22,527045⟩,⟨⟨782267,-34177,-36972,-2312947⟩,⟨-34177,990279,-4570,-95628⟩,⟨-36972,-4570,993373,283403⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[2500, 3750, 5000, 7500, 8750],[2500, 5000, 7500, 8750],[2500, 5000, 7500, 8750],[5000, 7500, 8750]⟩⟩
def ranges006 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank006 : scan 312 last006 ranges006 234 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
