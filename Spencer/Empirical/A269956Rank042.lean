module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 42 through 42 -/

namespace Spencer.Empirical.A269956.Check

def last042 : Slice := ⟨936695,⟨-53077,435721,386779,1635359⟩,⟨-259426,75804,22,552407⟩,⟨-72048,75079,515745,544617⟩,⟨⟨249871,98035,116236,-400951⟩,⟨98035,909182,-59581,885374⟩,⟨116236,-59581,956716,543862⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges042 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank042 : scan 3437 last042 ranges042 3398 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
