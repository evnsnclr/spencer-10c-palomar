module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 54 through 54 -/

namespace Spencer.Empirical.A269956.Check

def last054 : Slice := ⟨915256,⟨-35350,420058,238038,1373289⟩,⟨-251277,76719,10,516626⟩,⟨-69246,66213,466154,442997⟩,⟨⟨291063,103571,117127,-438578⟩,⟨103571,878899,-71807,868198⟩,⟨117127,-71807,952263,436781⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 7500]⟩⟩
def ranges054 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank054 : scan 3906 last054 ranges054 3867 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
