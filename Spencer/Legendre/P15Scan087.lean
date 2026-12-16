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

theorem scan_0631 : Covers (claim left.vals rm7 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false) := by
  exact checked (.z (.z (.leaf 1) (.leaf 2)) (.x (.leaf 2) (.leaf 1))) (by decide +kernel)

theorem scan_0632 : Covers (claim left.vals rm7 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX true) := by
  exact checked (.z (.leaf 6) (.x (.leaf 1) (.z (.leaf 6) (.leaf 6)))) (by decide +kernel)

theorem scan_0633 : Covers (claim left.vals rm7 .regular .middle) (((leftRect.cutX false).cutX true).cutX true) := by
  exact checked (.z (.x (.leaf 6) (.leaf 3)) (.x (.leaf 6) (.leaf 3))) (by decide +kernel)

theorem scan_0634 : Covers (claim left.vals rm7 .regular .middle) ((leftRect.cutX true).cutX false) := by
  exact checked (.z (.leaf 3) (.x (.x (.leaf 3) (.leaf 3)) (.leaf 3))) (by decide +kernel)

end Spencer.Legendre.P15
