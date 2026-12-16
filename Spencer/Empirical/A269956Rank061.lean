module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 61 through 61 -/

namespace Spencer.Empirical.A269956.Check

def last061 : Slice := ⟨874743,⟨-25108,411428,160936,1263044⟩,⟨-244664,77247,10,495170⟩,⟨-66579,58631,426767,371017⟩,⟨⟨318056,119351,111906,-408330⟩,⟨119351,873659,-68440,827122⟩,⟨111906,-68440,958939,346296⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7187, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges061 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank061 : scan 4218 last061 ranges061 4140 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
