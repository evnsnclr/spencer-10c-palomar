module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 14 through 14 -/

namespace Spencer.Empirical.A269956.Check

def last014 : Slice := ⟨539617,⟨-133173,522002,1646737,5004118⟩,⟨-252580,33338,22,412211⟩,⟨-76011,44806,593565,323963⟩,⟨⟨511623,-45968,-68142,-1571891⟩,⟨-45968,973162,-1394,512338⟩,⟨-68142,-1394,989373,601209⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[2500, 5000],[2500, 5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges014 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank014 : scan 1093 last014 ranges014 937 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
