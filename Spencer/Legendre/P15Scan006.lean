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

theorem scan_0044 : Covers (rank left.vals.W left.R left.H rm1 .middle) (((((leftRect.cutX true).cutX true).cutX true).cutX false).cutZ false) := by
  exact checked (.x (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0045 : Covers (rank left.vals.W left.R left.H rm1 .middle) (((((leftRect.cutX true).cutX true).cutX true).cutX false).cutZ true) := by
  exact checked (.x (.z (.leaf 2) (.x (.leaf 2) (.leaf 1))) (.leaf 1)) (by decide +kernel)

theorem scan_0046 : Covers (rank left.vals.W left.R left.H rm1 .middle) ((((leftRect.cutX true).cutX true).cutX true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0047 : Covers (rank left.vals.W left.R left.H rm2 .middle) (leftRect.cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0048 : Covers (rank left.vals.W left.R left.H rm2 .middle) (leftRect.cutX true) := by
  exact checked (.x (.leaf 2) (.x (.x (.leaf 2) (.leaf 1)) (.leaf 1))) (by decide +kernel)

theorem scan_0049 : Covers (rank left.vals.W left.R left.H rm3 .middle) leftRect := by
  exact checked (.x (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0050 : Covers (rank left.vals.W left.R left.H rm4 .middle) ((leftRect.cutX false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
