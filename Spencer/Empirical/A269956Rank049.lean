module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 49 through 49 -/

namespace Spencer.Empirical.A269956.Check

def last049 : Slice := ⟨930410,⟨-42821,426322,297799,1470182⟩,⟨-255180,76420,22,531474⟩,⟨-70653,70684,486372,489297⟩,⟨⟨276929,95148,117180,-454160⟩,⟨95148,886629,-70811,887441⟩,⟨117180,-70811,950351,486240⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 6250, 6875, 7500],[5000, 7500],[5000, 6250, 6875, 7500],[5000, 6250, 7500]⟩⟩
def ranges049 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank049 : scan 3710 last049 ranges049 3671 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
