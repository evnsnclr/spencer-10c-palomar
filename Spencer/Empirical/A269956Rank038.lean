module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 38 through 38 -/

namespace Spencer.Empirical.A269956.Check

def last038 : Slice := ⟨931659,⟨-58782,441663,440392,1748655⟩,⟨-261224,75353,46,564549⟩,⟨-72634,76602,536345,570497⟩,⟨⟨261567,87674,112794,-466842⟩,⟨87674,915377,-58385,917975⟩,⟨112794,-58385,955283,559211⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges038 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank038 : scan 3281 last038 ranges038 3242 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
