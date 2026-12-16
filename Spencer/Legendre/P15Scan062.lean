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

theorem scan_0441 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0442 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0443 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0444 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0445 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false) := by
  exact checked (.z (.leaf 1) (.x (.leaf 1) (.leaf 2))) (by decide +kernel)

theorem scan_0446 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0447 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.leaf 2) (.z (.leaf 2) (.x (.leaf 2) (.leaf 0)))) (by decide +kernel)

theorem scan_0448 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0449 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.z (.leaf 2) (.leaf 0))) (by decide +kernel)

end Spencer.Legendre.P15
