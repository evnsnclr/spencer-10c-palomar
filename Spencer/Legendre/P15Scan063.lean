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

theorem scan_0450 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.leaf 0)) (by decide +kernel)

theorem scan_0451 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.leaf 0)) (by decide +kernel)

theorem scan_0452 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0453 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0454 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0455 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0456 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0457 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0458 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true) := by
  exact checked (.z (.leaf 2) (.x (.z (.leaf 2) (.leaf 0)) (.leaf 0))) (by decide +kernel)

theorem scan_0459 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
