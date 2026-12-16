module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 55 through 55 -/

namespace Spencer.Empirical.A269956.Check

def last055 : Slice := ⟨911249,⟨-33863,418831,226591,1356122⟩,⟨-250414,76762,10,513669⟩,⟨-68920,65199,461004,433234⟩,⟨⟨294389,105553,116792,-434604⟩,⟨105553,878063,-71462,862754⟩,⟨116792,-71462,953066,426267⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 7500]⟩⟩
def ranges055 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank055 : scan 3945 last055 ranges055 3906 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
