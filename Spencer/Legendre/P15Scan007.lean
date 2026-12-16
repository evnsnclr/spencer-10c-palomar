module

public import Spencer.Legendre.P15Rows
public import Spencer.Legendre.P15Rates
public import Spencer.Closing.Cover

@[expose] public section

namespace Spencer.Legendre.P15
open Spencer.Closing
open Signs Check
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem scan_0051 : Covers (rank left.vals.W left.R left.H rm4 .middle) ((leftRect.cutX false).cutX true) := by
  exact checked (.x (.leaf 0) (.x (.z (.leaf 1) (.leaf 0)) (.leaf 1))) (by decide +kernel)

theorem scan_0052 : Covers (rank left.vals.W left.R left.H rm4 .middle) (leftRect.cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0053 : Covers (rank left.vals.W left.R left.H rm5 .middle) leftRect := by
  exact checked (.x (.x (.leaf 0) (.leaf 2)) (.leaf 1)) (by decide +kernel)

theorem scan_0054 : Covers (rank left.vals.W left.R left.H rm6 .middle) leftRect := by
  exact checked (.x (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0055 : Covers (rank left.vals.W left.R left.H rm7 .middle) leftRect := by
  exact checked (.x (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0056 : Covers (rank left.vals.W left.R left.H rm8 .middle) leftRect := by
  exact checked (.x (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0057 : Covers (rank left.vals.W left.R left.H rm9 .middle) leftRect := by
  exact checked (.x (.leaf 2) (.leaf 1)) (by decide +kernel)

end Spencer.Legendre.P15
