module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 40 through 40 -/

namespace Spencer.Empirical.A269956.Check

def last040 : Slice := ⟨934839,⟨-55947,438630,413344,1689885⟩,⟨-260383,75598,46,558535⟩,⟨-72355,75933,525663,558123⟩,⟨⟨253119,93763,115239,-423685⟩,⟨93763,910945,-57300,897016⟩,⟨115239,-57300,958475,554474⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges040 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank040 : scan 3359 last040 ranges040 3320 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
