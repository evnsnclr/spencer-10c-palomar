module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 37 through 37 -/

namespace Spencer.Empirical.A269956.Check

def last037 : Slice := ⟨929585,⟨-60185,443228,454095,1779173⟩,⟨-261602,75214,46,567493⟩,⟨-72765,76865,542066,576237⟩,⟨⟨267910,83788,111023,-497233⟩,⟨83788,916579,-59524,929912⟩,⟨111023,-59524,953374,561150⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges037 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank037 : scan 3242 last037 ranges037 3203 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
