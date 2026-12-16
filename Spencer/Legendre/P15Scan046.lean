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

theorem scan_0312 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX true).cutZ false).cutX false) := by
  exact checked (.z (.leaf 5) (.x (.z (.leaf 5) (.leaf 3)) (.leaf 5))) (by decide +kernel)

theorem scan_0313 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX true).cutZ false).cutX true) := by
  exact checked (.z (.x (.leaf 5) (.leaf 4)) (.leaf 5)) (by decide +kernel)

theorem scan_0314 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX true).cutZ true) := by
  exact checked (.x (.leaf 3) (.leaf 5)) (by decide +kernel)

theorem scan_0315 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false) := by
  exact checked (.x (.z (.leaf 4) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0316 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutZ false).cutX false) := by
  exact checked (.z (.leaf 4) (.x (.x (.leaf 5) (.leaf 4)) (.leaf 4))) (by decide +kernel)

end Spencer.Legendre.P15
