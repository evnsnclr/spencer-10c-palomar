module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 64 through 64 -/

namespace Spencer.Empirical.A269956.Check

def last064 : Slice := ⟨817648,⟨-16498,403560,100878,1184462⟩,⟨-237994,77730,22,475336⟩,⟨-63513,51338,388335,306591⟩,⟨⟨347224,134335,119142,-367736⟩,⟨134335,876745,-59804,778807⟩,⟨119142,-59804,965173,252302⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000],[5000],[5000],[2500, 5000, 6250, 6875, 7187, 7500],[2500, 5000, 7500],[5000],[5000]⟩⟩
def ranges064 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank064 : scan 4531 last064 ranges064 4375 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
