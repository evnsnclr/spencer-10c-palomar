module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 79 through 79 -/

namespace Spencer.Empirical.A269956.Check

def last079 : Slice := ⟨424853,⟨-2,206431,0,608061⟩,⟨-147808,21653,200269,92170⟩,⟨-27411,29583,116683,22266⟩,⟨⟨841667,22400,136804,27345⟩,⟨22400,987760,-8052,280697⟩,⟨136804,-8052,773121,-431478⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges079 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank079 : scan 7500 last079 ranges079 7187 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
