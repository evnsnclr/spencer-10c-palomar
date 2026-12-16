module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 63 through 63 -/

namespace Spencer.Empirical.A269956.Check

def last063 : Slice := ⟨847824,⟨-19266,406283,120566,1210020⟩,⟨-240327,77145,10,482834⟩,⟨-64604,53556,404260,328738⟩,⟨⟨344103,128179,114686,-400564⟩,⟨128179,874192,-64507,797360⟩,⟨114686,-64507,962325,300724⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000],[5000, 7500]⟩⟩
def ranges063 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank063 : scan 4375 last063 ranges063 4296 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
