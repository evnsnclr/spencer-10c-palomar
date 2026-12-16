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

theorem scan_0305 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.leaf 4) (.x (.leaf 5) (.z (.leaf 4) (.leaf 5)))) (by decide +kernel)

theorem scan_0306 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ false).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0307 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0308 : Covers (claim left.vals rm2 .regular .middle) ((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX true).cutZ false).cutX false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0309 : Covers (claim left.vals rm2 .regular .middle) (((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX true).cutZ false).cutX true).cutZ false) := by
  exact checked (.z (.x (.z (.leaf 5) (.leaf 3)) (.leaf 5)) (.leaf 3)) (by decide +kernel)

theorem scan_0310 : Covers (claim left.vals rm2 .regular .middle) (((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX true).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0311 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX false).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

end Spencer.Legendre.P15
