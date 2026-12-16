module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 70 through 70 -/

namespace Spencer.Empirical.A269956.Check

def last070 : Slice := ⟨611733,⟨-2,359871,0,1036070⟩,⟨-206291,69965,22,376048⟩,⟨-44739,18411,240454,64073⟩,⟨⟨528978,176270,63283,-324688⟩,⟨176270,898312,-33082,535803⟩,⟨63283,-33082,988972,-40468⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges070 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank070 : scan 5468 last070 ranges070 5312 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
