module

public import Spencer.Empirical.A269956RankScan

@[expose] public section

/-! # Matrix and support arithmetic on strips 5 through 5 -/

namespace Spencer.Empirical.A269956.Check

def last005 : Slice := ⟨211190,⟨-138531,505260,2218279,8117292⟩,⟨-237297,29231,10,485370⟩,⟨-65946,51924,22,536451⟩,⟨⟨827207,-30583,-28508,-2425646⟩,⟨-30583,991751,-4208,-57595⟩,⟨-28508,-4208,995049,238326⟩⟩,[1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000],⟨[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500],[5000, 7500]⟩⟩
def ranges005 : List (ℤ × Slice) := [
]

set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

theorem rank005 : scan 234 last005 ranges005 195 = true := by
  decide +kernel

end Spencer.Empirical.A269956.Check
