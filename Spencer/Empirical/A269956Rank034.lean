module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 34 through 34 -/

namespace Spencer.Empirical.A269956.Check

def last034 : Slice := ⟨921419,⟨-64379,448173,496272,1877782⟩,⟨-262576,74724,22,576017⟩,⟨-73138,77435,560759,591651⟩,⟨⟨292902,70832,105299,-611925⟩,⟨70832,915861,-64041,974259⟩,⟨105299,-64041,946402,561780⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges034 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank034 : scan 3125 last034 ranges034 3085 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
