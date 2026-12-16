module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 1 through 1 -/

namespace Spencer.Empirical.A269956.Check

def last001 : Slice := ⟨89970,⟨-143538,528903,2276465,9365843⟩,⟨-234339,27852,4,493190⟩,⟨-69052,48535,46,536594⟩,⟨⟨933757,-14885,-8876,-2676173⟩,⟨-14885,996655,-1995,246181⟩,⟨-8876,-1995,998809,157689⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges001 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank001 : scan 78 last001 ranges001 39 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
