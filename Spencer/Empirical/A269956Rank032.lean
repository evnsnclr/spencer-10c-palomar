module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 32 through 32 -/

namespace Spencer.Empirical.A269956.Check

def last032 : Slice := ⟨914536,⟨-67081,451622,524788,1948546⟩,⟨-263085,74303,10,581289⟩,⟨-73373,77572,573729,600210⟩,⟨⟨301744,65809,104427,-653619⟩,⟨65809,921026,-64630,1002518⟩,⟨104427,-64630,942690,547143⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 6250, 7500]⟩⟩
def ranges032 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank032 : scan 3046 last032 ranges032 3007 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
