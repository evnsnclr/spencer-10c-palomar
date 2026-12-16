module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 84 through 84 -/

namespace Spencer.Empirical.A269956.Check

def last084 : Slice := ⟨294194,⟨-2,92110,0,298307⟩,⟨-65685,2,197789,0⟩,⟨-22458,20664,80207,10680⟩,⟨⟨996930,-5120,28218,16714⟩,⟨-5120,991125,49635,80819⟩,⟨28218,49635,720877,-223627⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500, 8750],[5000, 7500, 8750],[5000, 7500],[5000, 7500],[5000, 7500, 8750],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges084 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank084 : scan 9375 last084 ranges084 8750 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
