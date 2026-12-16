module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 20 through 20 -/

namespace Spencer.Empirical.A269956.Check

def last020 : Slice := ⟨733647,⟨-105394,510302,1019070,3366087⟩,⟨-262114,59681,22,577053⟩,⟨-77459,67119,667188,574407⟩,⟨⟨359973,15711,21989,-1048731⟩,⟨15711,956051,-18032,987830⟩,⟨21989,-18032,970547,573294⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[2500, 5000, 7500],[2500, 5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges020 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank020 : scan 2031 last020 ranges020 1875 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
