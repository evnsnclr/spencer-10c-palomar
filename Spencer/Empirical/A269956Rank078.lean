module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 78 through 78 -/

namespace Spencer.Empirical.A269956.Check

def last078 : Slice := ⟨436066,⟨-2,234513,0,678632⟩,⟨-157871,29153,149152,128207⟩,⟨-30477,24100,134030,3266⟩,⟨⟨799873,46046,119243,-28534⟩,⟨46046,974200,-7478,319038⟩,⟨119243,-7478,809842,-465602⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000],[5000],[5000, 7500],[5000, 7500],[5000],[5000, 7500]⟩⟩
def ranges078 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank078 : scan 7187 last078 ranges078 6875 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
