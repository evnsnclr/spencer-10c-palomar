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

theorem scan_0237 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutX true) := by
  exact checked (.z (.z (.z (.leaf 0) (.leaf 0)) (.leaf 0)) (.leaf 0)) (by decide +kernel)

theorem scan_0238 : Covers (claim left.vals rm2 .regular .middle) ((((leftRect.cutX false).cutX true).cutX true).cutZ true) := by
  exact checked (.z (.leaf 0) (.leaf 2)) (by decide +kernel)

theorem scan_0239 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ false).cutZ false) := by
  exact checked (.x (.z (.leaf 1) (.leaf 2)) (.leaf 1)) (by decide +kernel)

theorem scan_0240 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ false).cutZ true).cutX false) := by
  exact checked (.z (.leaf 2) (.x (.z (.leaf 2) (.leaf 0)) (.leaf 2))) (by decide +kernel)

theorem scan_0241 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ false).cutZ true).cutX true) := by
  exact checked (.x (.z (.leaf 1) (.leaf 2)) (.leaf 1)) (by decide +kernel)

end Spencer.Legendre.P15
