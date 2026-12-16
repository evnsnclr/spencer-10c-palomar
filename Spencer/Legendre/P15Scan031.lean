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

theorem scan_0214 : Covers (claim left.vals rm2 .regular .middle) (((leftRect.cutX false).cutX false).cutZ true) := by
  exact checked (.x (.leaf 0) (.x (.x (.leaf 0) (.leaf 2)) (.leaf 2))) (by decide +kernel)

theorem scan_0215 : Covers (claim left.vals rm2 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0216 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0217 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.leaf 1) (.leaf 2)) (by decide +kernel)

theorem scan_0218 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.z (.leaf 1) (.leaf 2)) (.leaf 2)) (by decide +kernel)

theorem scan_0219 : Covers (claim left.vals rm2 .regular .middle) ((((leftRect.cutX false).cutX true).cutX false).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0220 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ false).cutZ false) := by
  exact checked (.x (.leaf 1) (.leaf 2)) (by decide +kernel)

theorem scan_0221 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0222 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

end Spencer.Legendre.P15
