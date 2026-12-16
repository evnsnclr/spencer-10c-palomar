module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 80 through 80 -/

namespace Spencer.Empirical.A269956.Check

def last080 : Slice := ⟨408308,⟨-2,178834,0,543974⟩,⟨-135835,15776,256346,65073⟩,⟨-21745,32795,89696,28731⟩,⟨⟨876333,3828,143148,69808⟩,⟨3828,999820,-6829,254364⟩,⟨143148,-6829,739809,-399987⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges080 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank080 : scan 7812 last080 ranges080 7500 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
