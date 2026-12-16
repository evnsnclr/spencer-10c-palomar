module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 24 through 24 -/

namespace Spencer.Empirical.A269956.Check

def last024 : Slice := ⟨833328,⟨-86896,481657,757607,2626035⟩,⟨-264067,69046,46,601974⟩,⟨-75379,74504,656889,619683⟩,⟨⟨320576,41151,76299,-824825⟩,⟨41151,943869,-42336,1058417⟩,⟨76299,-42336,959702,545489⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 6250, 7500]⟩⟩
def ranges024 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank024 : scan 2500 last024 ranges024 2421 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
