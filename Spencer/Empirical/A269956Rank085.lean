module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 85 through 85 -/

namespace Spencer.Empirical.A269956.Check

def last085 : Slice := ⟨299942,⟨-2,72111,0,242386⟩,⟨-33418,2,113485,0⟩,⟨-34074,2,118521,0⟩,⟨⟨999294,-1991,13858,1902⟩,⟨-1991,994387,39066,4944⟩,⟨13858,39066,728116,-195300⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500, 8750],[5000, 7500, 8750],[5000, 7500, 8750],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges085 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank085 : scan 9687 last085 ranges085 9375 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
