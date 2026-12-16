module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 60 through 60 -/

namespace Spencer.Empirical.A269956.Check

def last060 : Slice := ⟨886604,⟨-26458,412679,171653,1277159⟩,⟨-245688,76876,22,498787⟩,⟨-67011,59585,434683,382072⟩,⟨⟨317078,116162,114102,-421283⟩,⟨116162,876074,-69469,834953⟩,⟨114102,-69469,956758,366957⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges060 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank060 : scan 4140 last060 ranges060 4101 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
