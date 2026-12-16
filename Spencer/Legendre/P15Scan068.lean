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

theorem scan_0489 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ true).cutX false).cutX false) := by
  exact checked (.z (.z (.x (.leaf 2) (.leaf 6)) (.leaf 6)) (.leaf 6)) (by decide +kernel)

theorem scan_0490 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ true).cutX false).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0491 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ true).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0492 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0493 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutZ false) := by
  exact checked (.z (.leaf 1) (.leaf 2)) (by decide +kernel)

theorem scan_0494 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutZ true).cutX false) := by
  exact checked (.z (.x (.leaf 2) (.z (.leaf 2) (.leaf 0))) (.leaf 0)) (by decide +kernel)

theorem scan_0495 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutZ true).cutX true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0496 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ false) := by
  exact checked (.leaf 6) (by decide +kernel)

end Spencer.Legendre.P15
