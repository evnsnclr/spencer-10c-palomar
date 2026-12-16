module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 81 through 81 -/

namespace Spencer.Empirical.A269956.Check

def last081 : Slice := ⟨383709,⟨-2,152741,0,467107⟩,⟨-121327,11333,263975,45333⟩,⟨-15244,33401,60986,27892⟩,⟨⟨923797,-5030,127888,99156⟩,⟨-5030,999667,8145,199012⟩,⟨127888,8145,718571,-366236⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges081 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank081 : scan 8125 last081 ranges081 7812 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
