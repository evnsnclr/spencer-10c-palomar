module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 13 through 13 -/

namespace Spencer.Empirical.A269956.Check

def last013 : Slice := ⟨494095,⟨-136613,517753,1771423,5419490⟩,⟨-250184,33270,22,431380⟩,⟨-74529,43121,541398,303683⟩,⟨⟨550736,-48122,-71342,-1689043⟩,⟨-48122,975006,-4038,375676⟩,⟨-71342,-4038,988016,547334⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[2500, 5000],[2500, 5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges013 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank013 : scan 937 last013 ranges013 781 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
