module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 66 through 66 -/

namespace Spencer.Empirical.A269956.Check

def last066 : Slice := ⟨750305,⟨-5291,391668,30925,1153562⟩,⟨-228042,76691,22,448413⟩,⟨-58341,40168,341103,221853⟩,⟨⟨407255,152211,102431,-365823⟩,⟨152211,879864,-52301,712095⟩,⟨102431,-52301,973960,154853⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[2500, 5000, 7500],[5000],[5000]⟩⟩
def ranges066 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank066 : scan 4843 last066 ranges066 4687 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
