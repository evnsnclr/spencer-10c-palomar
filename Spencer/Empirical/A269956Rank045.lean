module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 45 through 45 -/

namespace Spencer.Empirical.A269956.Check

def last045 : Slice := ⟨936318,⟨-48715,431561,347866,1559447⟩,⟨-257771,76080,22,543282⟩,⟨-71519,73456,502012,522373⟩,⟨⟨254921,99079,115993,-405350⟩,⟨99079,901578,-63178,876677⟩,⟨115993,-63178,955189,527192⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges045 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank045 : scan 3554 last045 ranges045 3515 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
