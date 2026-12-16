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

theorem scan_0513 : Covers (claim left.vals rm4 .regular .middle) (((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutZ true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0514 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0515 : Covers (claim left.vals rm4 .regular .middle) (((leftRect.cutX true).cutX true).cutZ true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0516 : Covers (claim left.vals rm5 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0517 : Covers (claim left.vals rm5 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0518 : Covers (claim left.vals rm5 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutZ true) := by
  exact checked (.x (.x (.z (.leaf 0) (.leaf 2)) (.leaf 0)) (.leaf 0)) (by decide +kernel)

theorem scan_0519 : Covers (claim left.vals rm5 .regular .middle) (((((((leftRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutZ false).cutX false) := by
  exact checked (.z (.leaf 2) (.x (.leaf 1) (.leaf 2))) (by decide +kernel)

theorem scan_0520 : Covers (claim left.vals rm5 .regular .middle) (((((((leftRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutZ false).cutX true) := by
  exact checked (.z (.leaf 0) (.x (.leaf 2) (.leaf 0))) (by decide +kernel)

end Spencer.Legendre.P15
