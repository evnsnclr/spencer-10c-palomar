module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 62 through 62 -/

namespace Spencer.Empirical.A269956.Check

def last062 : Slice := ⟨861849,⟨-22172,408888,140426,1235578⟩,⟨-242543,77213,46,489071⟩,⟨-65634,56132,415704,349936⟩,⟨⟨331533,123475,113717,-405382⟩,⟨123475,873717,-66732,812996⟩,⟨113717,-66732,960214,324702⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges062 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank062 : scan 4296 last062 ranges062 4218 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
