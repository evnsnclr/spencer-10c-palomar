module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 77 through 77 -/

namespace Spencer.Empirical.A269956.Check

def last077 : Slice := ⟨446834,⟨-2,262707,0,767515⟩,⟨-167215,38026,116918,172934⟩,⟨-30328,19713,137922,4⟩,⟨⟨751853,74836,112144,-106945⟩,⟨74836,956280,-3826,349934⟩,⟨112144,-3826,852287,-468469⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000],[5000],[2500, 5000, 7500],[2500, 5000, 6250, 7500],[5000],[5000, 7500]⟩⟩
def ranges077 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank077 : scan 6875 last077 ranges077 6562 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
