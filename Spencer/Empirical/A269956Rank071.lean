module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 71 through 71 -/

namespace Spencer.Empirical.A269956.Check

def last071 : Slice := ⟨580863,⟨-2,349970,0,991246⟩,⟨-200888,67111,46,353536⟩,⟨-40857,14066,215227,30759⟩,⟨⟨562155,178555,51349,-312936⟩,⟨178555,900247,-28730,484947⟩,⟨51349,-28730,991725,-75701⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges071 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank071 : scan 5625 last071 ranges071 5468 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
