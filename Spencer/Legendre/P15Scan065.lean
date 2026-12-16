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

theorem scan_0468 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ true).cutX false).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0469 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ true).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0470 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ true).cutX false).cutZ true).cutX true).cutZ true) := by
  exact checked (.x (.leaf 0) (.x (.z (.leaf 0) (.leaf 2)) (.leaf 2))) (by decide +kernel)

theorem scan_0471 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ true).cutX true).cutX false) := by
  exact checked (.z (.z (.leaf 0) (.x (.leaf 0) (.leaf 2))) (.leaf 2)) (by decide +kernel)

theorem scan_0472 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ true).cutX true).cutX true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0473 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ true).cutX true).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.leaf 2) (.x (.z (.leaf 2) (.leaf 1)) (.leaf 1))) (by decide +kernel)

theorem scan_0474 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ true).cutX true).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

end Spencer.Legendre.P15
