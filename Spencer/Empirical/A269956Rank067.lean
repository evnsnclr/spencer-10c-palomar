module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 67 through 67 -/

namespace Spencer.Empirical.A269956.Check

def last067 : Slice := ⟨714656,⟨-2,384814,0,1111600⟩,⟨-222736,75677,46,432930⟩,⟨-55338,34442,316570,180206⟩,⟨⟨432818,160289,95953,-351162⟩,⟨160289,887758,-45238,671782⟩,⟨95953,-45238,978862,95786⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges067 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank067 : scan 5000 last067 ranges067 4843 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
