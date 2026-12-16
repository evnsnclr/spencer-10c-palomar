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

theorem scan_0265 : Covers (claim left.vals rm2 .regular .middle) ((((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.x (.z (.x (.leaf 5) (.leaf 4)) (.leaf 5)) (.leaf 4)) (by decide +kernel)

theorem scan_0266 : Covers (claim left.vals rm2 .regular .middle) ((((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0267 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0268 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ true).cutX false) := by
  exact checked (.x (.z (.x (.leaf 2) (.leaf 1)) (.leaf 2)) (.leaf 1)) (by decide +kernel)

theorem scan_0269 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0270 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false).cutX false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0271 : Covers (claim left.vals rm2 .regular .middle) ((((((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX false) := by
  exact checked (.leaf 6) (by decide +kernel)

end Spencer.Legendre.P15
