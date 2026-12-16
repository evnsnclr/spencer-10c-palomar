module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 51 through 51 -/

namespace Spencer.Empirical.A269956.Check

def last051 : Slice := ⟨925321,⟨-39814,423767,273277,1429173⟩,⟨-253695,76557,10,525489⟩,⟨-70129,69011,479505,471220⟩,⟨⟨283603,97866,117698,-453546⟩,⟨97866,882343,-72661,884804⟩,⟨117698,-72661,949768,465348⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 6250, 7500]⟩⟩
def ranges051 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank051 : scan 3789 last051 ranges051 3750 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
