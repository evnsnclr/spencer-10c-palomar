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

theorem scan_0475 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX false).cutX false).cutZ false).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0476 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX false).cutX false).cutZ false).cutZ true) := by
  exact checked (.x (.leaf 0) (.z (.x (.leaf 0) (.leaf 2)) (.leaf 2))) (by decide +kernel)

theorem scan_0477 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX false).cutX false).cutZ true).cutZ false) := by
  exact checked (.x (.z (.x (.leaf 0) (.leaf 2)) (.leaf 2)) (.leaf 2)) (by decide +kernel)

theorem scan_0478 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX false).cutX false).cutZ true).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0479 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX false).cutX true).cutZ false).cutZ false) := by
  exact checked (.x (.z (.x (.leaf 0) (.leaf 2)) (.leaf 2)) (.leaf 2)) (by decide +kernel)

theorem scan_0480 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX false).cutX true).cutZ false).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0481 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutZ false).cutX false).cutX true).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

end Spencer.Legendre.P15
