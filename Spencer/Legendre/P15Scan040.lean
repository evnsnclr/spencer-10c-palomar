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

theorem scan_0272 : Covers (claim left.vals rm2 .regular .middle) ((((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX true).cutZ false).cutX false) := by
  exact checked (.z (.x (.leaf 6) (.z (.leaf 5) (.leaf 6))) (.leaf 6)) (by decide +kernel)

theorem scan_0273 : Covers (claim left.vals rm2 .regular .middle) ((((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX true).cutZ false).cutX true) := by
  exact checked (.z (.leaf 5) (.x (.leaf 6) (.leaf 5))) (by decide +kernel)

theorem scan_0274 : Covers (claim left.vals rm2 .regular .middle) (((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0275 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0276 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0277 : Covers (claim left.vals rm2 .regular .middle) ((((leftRect.cutX true).cutX false).cutZ true).cutX false) := by
  exact checked (.z (.z (.x (.leaf 0) (.leaf 2)) (.leaf 2)) (.leaf 2)) (by decide +kernel)

end Spencer.Legendre.P15
