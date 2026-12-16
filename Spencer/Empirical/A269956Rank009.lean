module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 9 through 9 -/

namespace Spencer.Empirical.A269956.Check

def last009 : Slice := ⟨370940,⟨-137337,502522,2027997,6563566⟩,⟨-243450,31508,10,465241⟩,⟨-69010,50491,152586,446216⟩,⟨⟨677381,-42300,-57647,-2035606⟩,⟨-42300,983682,-6183,20689⟩,⟨-57647,-6183,989426,435077⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges009 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank009 : scan 546 last009 ranges009 468 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
