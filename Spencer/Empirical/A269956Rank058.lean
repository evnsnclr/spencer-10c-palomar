module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 58 through 58 -/

namespace Spencer.Empirical.A269956.Check

def last058 : Slice := ⟨897355,⟨-29410,415153,193158,1307294⟩,⟨-247659,76852,22,504771⟩,⟨-67832,61941,445507,402967⟩,⟨⟨306820,111771,115368,-425414⟩,⟨111771,876449,-70303,846314⟩,⟨115368,-70303,955356,391981⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges058 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank058 : scan 4062 last058 ranges058 4023 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
