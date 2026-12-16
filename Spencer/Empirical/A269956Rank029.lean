module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 29 through 29 -/

namespace Spencer.Empirical.A269956.Check

def last029 : Slice := ⟨892675,⟨-74137,460873,597522,2144239⟩,⟨-263915,73410,46,591662⟩,⟨-73991,77604,596330,614859⟩,⟨⟨300951,57890,96579,-689208⟩,⟨57890,930034,-59250,1019684⟩,⟨96579,-59250,946111,551574⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 6250, 6875, 7500]⟩⟩
def ranges029 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank029 : scan 2890 last029 ranges029 2812 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
