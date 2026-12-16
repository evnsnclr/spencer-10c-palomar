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

theorem scan_0482 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX true).cutX false).cutZ false) := by
  exact checked (.x (.leaf 2) (.z (.x (.leaf 2) (.leaf 1)) (.leaf 1))) (by decide +kernel)

theorem scan_0483 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX true).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0484 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX true).cutX true) := by
  exact checked (.z (.leaf 6) (.leaf 1)) (by decide +kernel)

theorem scan_0485 : Covers (claim left.vals rm4 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ true) := by
  exact checked (.x (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0486 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ false).cutX false).cutZ false) := by
  exact checked (.x (.leaf 0) (.leaf 2)) (by decide +kernel)

theorem scan_0487 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ false).cutX false).cutZ true) := by
  exact checked (.x (.leaf 2) (.z (.leaf 3) (.leaf 6))) (by decide +kernel)

theorem scan_0488 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ false).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

end Spencer.Legendre.P15
