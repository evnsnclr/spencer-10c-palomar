module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 22 through 22 -/

namespace Spencer.Empirical.A269956.Check

def last022 : Slice := ⟨791735,⟨-95580,494612,861678,2972410⟩,⟨-263673,66551,46,599965⟩,⟨-76330,72505,687406,611504⟩,⟨⟨328103,32839,57782,-898572⟩,⟨32839,945228,-35155,1052563⟩,⟨57782,-35155,963385,568299⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[2500, 5000, 7500],[5000, 7500],[5000, 7500],[5000, 6250, 6875, 7500]⟩⟩
def ranges022 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank022 : scan 2343 last022 ranges022 2187 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
