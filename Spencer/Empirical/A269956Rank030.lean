module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 30 through 30 -/

namespace Spencer.Empirical.A269956.Check

def last030 : Slice := ⟨902169,⟨-71511,457067,567767,2062224⟩,⟨-263656,74016,10,587662⟩,⟨-73745,77860,585506,609902⟩,⟨⟨279756,72055,98128,-591453⟩,⟨72055,925306,-53550,972368⟩,⟨98128,-53550,958267,589000⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 7500],[5000, 7500],[5000, 6250, 6562, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges030 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank030 : scan 2968 last030 ranges030 2890 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
