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

theorem scan_0242 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ true).cutX false).cutZ false).cutX false) := by
  exact checked (.z (.leaf 0) (.leaf 0)) (by decide +kernel)

theorem scan_0243 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ true).cutX false).cutZ false).cutX true) := by
  exact checked (.z (.x (.leaf 0) (.leaf 2)) (.leaf 0)) (by decide +kernel)

theorem scan_0244 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ true).cutX false).cutZ true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0245 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.x (.leaf 2) (.z (.x (.leaf 2) (.leaf 1)) (.leaf 2))) (by decide +kernel)

theorem scan_0246 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ true).cutX true).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0247 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX true).cutX false).cutZ false).cutX true).cutZ false).cutZ false) := by
  exact checked (.x (.leaf 1) (.leaf 4)) (by decide +kernel)

end Spencer.Legendre.P15
