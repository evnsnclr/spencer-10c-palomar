module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 31 through 31 -/

namespace Spencer.Empirical.A269956.Check

def last031 : Slice := ⟨910677,⟨-68421,453401,539222,1985167⟩,⟨-263301,74072,46,583762⟩,⟨-73493,77576,579164,603977⟩,⟨⟨304072,63945,103328,-666874⟩,⟨63945,923859,-63742,1009900⟩,⟨103328,-63742,942551,543970⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000],[5000],[5000],[5000],[5000, 7500],[5000, 7500],[5000, 6250, 7500],[5000, 6250, 7500]⟩⟩
def ranges031 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank031 : scan 3007 last031 ranges031 2968 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
