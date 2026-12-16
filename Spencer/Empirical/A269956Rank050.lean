module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 50 through 50 -/

namespace Spencer.Empirical.A269956.Check

def last050 : Slice := ⟨928008,⟨-41344,425054,285616,1449583⟩,⟨-254462,76501,22,528506⟩,⟨-70402,69890,482939,480464⟩,⟨⟨281662,96004,117731,-459288⟩,⟨96004,883730,-72880,890560⟩,⟨117731,-72880,948937,473967⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges050 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank050 : scan 3750 last050 ranges050 3710 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
