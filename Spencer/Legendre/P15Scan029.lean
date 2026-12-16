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

theorem scan_0203 : Covers (claim left.vals rm1 .regular .middle) (((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.x (.z (.leaf 6) (.leaf 6)) (.z (.leaf 6) (.leaf 6))) (by decide +kernel)

theorem scan_0204 : Covers (claim left.vals rm1 .regular .middle) (((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 6) (.x (.z (.leaf 6) (.leaf 6)) (.leaf 3))) (by decide +kernel)

theorem scan_0205 : Covers (claim left.vals rm1 .regular .middle) ((((leftRect.cutX true).cutX true).cutZ true).cutZ false) := by
  exact checked (.x (.leaf 6) (.z (.leaf 6) (.z (.leaf 3) (.leaf 5)))) (by decide +kernel)

theorem scan_0206 : Covers (claim left.vals rm1 .regular .middle) ((((leftRect.cutX true).cutX true).cutZ true).cutZ true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0207 : Covers (claim left.vals rm2 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
