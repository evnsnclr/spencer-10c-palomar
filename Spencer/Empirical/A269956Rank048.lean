module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 48 through 48 -/

namespace Spencer.Empirical.A269956.Check

def last048 : Slice := ⟨932405,⟨-44301,427604,310115,1491353⟩,⟨-255868,76344,10,534431⟩,⟨-70889,71444,489995,497905⟩,⟨⟨270841,95428,116711,-442853⟩,⟨95428,889607,-68022,882260⟩,⟨116711,-68022,952717,499022⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges048 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank048 : scan 3671 last048 ranges048 3632 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
