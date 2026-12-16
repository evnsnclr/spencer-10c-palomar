module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 18 through 18 -/

namespace Spencer.Empirical.A269956.Check

def last018 : Slice := ⟨674582,⟨-115164,521182,1200915,3955077⟩,⟨-259676,50136,46,522799⟩,⟨-77920,60329,674817,510155⟩,⟨⟨401606,-6779,-14021,-1202526⟩,⟨-6779,963190,-8171,880366⟩,⟨-14021,-8171,978627,557513⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[2500, 5000, 7500],[2500, 5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges018 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank018 : scan 1718 last018 ranges018 1562 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
