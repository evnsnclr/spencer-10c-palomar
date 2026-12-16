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

theorem scan_0426 : Covers (claim left.vals rm4 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ false) := by
  exact checked (.x (.leaf 1) (.leaf 2)) (by decide +kernel)

theorem scan_0427 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0428 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0429 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0430 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0431 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0432 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0433 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0434 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0435 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0436 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0437 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0438 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0439 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0440 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
