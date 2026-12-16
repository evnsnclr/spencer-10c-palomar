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

theorem scan_0394 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX false).cutZ true).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.x (.leaf 0) (.z (.leaf 2) (.leaf 0)))) (by decide +kernel)

theorem scan_0395 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0396 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0397 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0398 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0399 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0400 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0401 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0402 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.x (.leaf 0) (.z (.leaf 2) (.leaf 0)))) (by decide +kernel)

theorem scan_0403 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
