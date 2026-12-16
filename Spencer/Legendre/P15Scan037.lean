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

theorem scan_0253 : Covers (claim left.vals rm2 .regular .middle) (((((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutX true).cutZ true) := by
  exact checked (.x (.leaf 5) (.z (.leaf 4) (.x (.leaf 5) (.leaf 4)))) (by decide +kernel)

theorem scan_0254 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0255 : Covers (claim left.vals rm2 .regular .middle) ((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutX false).cutX false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0256 : Covers (claim left.vals rm2 .regular .middle) ((((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutX false).cutX true).cutZ false).cutZ false) := by
  exact checked (.x (.leaf 6) (.z (.leaf 5) (.x (.leaf 6) (.leaf 5)))) (by decide +kernel)

theorem scan_0257 : Covers (claim left.vals rm2 .regular .middle) ((((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutX false).cutX true).cutZ false).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0258 : Covers (claim left.vals rm2 .regular .middle) (((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutX false).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0259 : Covers (claim left.vals rm2 .regular .middle) (((((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutX true).cutZ false).cutX false).cutZ false).cutX false) := by
  exact checked (.z (.x (.z (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 5)) (by decide +kernel)

end Spencer.Legendre.P15
