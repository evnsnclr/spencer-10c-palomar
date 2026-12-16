module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 75 through 75 -/

namespace Spencer.Empirical.A269956.Check

def last075 : Slice := ⟨474464,⟨-2,290038,0,852011⟩,⟨-176325,46849,73431,224580⟩,⟨-27282,14817,130776,1⟩,⟨⟨703474,108083,94931,-201147⟩,⟨108083,935735,3487,360305⟩,⟨94931,3487,911269,-420030⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000],[5000],[5000, 7500],[5000, 7500],[5000],[5000]⟩⟩
def ranges075 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank075 : scan 6406 last075 ranges075 6250 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
