module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 19 through 19 -/

namespace Spencer.Empirical.A269956.Check

def last019 : Slice := ⟨704113,⟨-110314,516578,1106772,3651426⟩,⟨-260991,55277,22,554583⟩,⟨-77812,63830,675962,545654⟩,⟨⟨374977,3790,4026,-1108220⟩,⟨3790,962172,-10295,937885⟩,⟨4026,-10295,976493,560533⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[2500, 5000, 7500],[2500, 5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges019 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank019 : scan 1875 last019 ranges019 1718 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
