module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 16 through 16 -/

namespace Spencer.Empirical.A269956.Check

def last016 : Slice := ⟨612890,⟨-124698,524379,1410673,4514120⟩,⟨-256587,38341,1,433717⟩,⟨-77690,52708,659940,423715⟩,⟨⟨445977,-28861,-39677,-1361137⟩,⟨-28861,971846,-25,722616⟩,⟨-39677,-25,987621,601297⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[2500, 5000],[2500, 5000],[5000],[5000],[2500, 5000, 7500],[2500, 5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges016 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank016 : scan 1406 last016 ranges016 1250 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
