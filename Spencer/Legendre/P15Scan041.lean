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

theorem scan_0278 : Covers (claim left.vals rm2 .regular .middle) ((((leftRect.cutX true).cutX false).cutZ true).cutX true) := by
  exact checked (.x (.z (.x (.leaf 2) (.leaf 1)) (.leaf 2)) (.leaf 6)) (by decide +kernel)

theorem scan_0279 : Covers (claim left.vals rm2 .regular .middle) (((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ false) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0280 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0281 : Covers (claim left.vals rm2 .regular .middle) ((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0282 : Covers (claim left.vals rm2 .regular .middle) ((((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0283 : Covers (claim left.vals rm2 .regular .middle) ((((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutX false).cutZ true) := by
  exact checked (.x (.z (.leaf 4) (.x (.leaf 5) (.leaf 4))) (.leaf 4)) (by decide +kernel)

theorem scan_0284 : Covers (claim left.vals rm2 .regular .middle) (((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0285 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0286 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0287 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

end Spencer.Legendre.P15
