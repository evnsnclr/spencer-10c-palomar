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

theorem scan_0571 : Covers (claim left.vals rm5 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0572 : Covers (claim left.vals rm5 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0573 : Covers (claim left.vals rm5 .regular .middle) (((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true) := by
  exact checked (.z (.leaf 3) (.leaf 6)) (by decide +kernel)

theorem scan_0574 : Covers (claim left.vals rm5 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX false).cutX false) := by
  exact checked (.z (.x (.z (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0575 : Covers (claim left.vals rm5 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0576 : Covers (claim left.vals rm5 .regular .middle) (((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0577 : Covers (claim left.vals rm5 .regular .middle) ((((leftRect.cutX true).cutX false).cutZ false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0578 : Covers (claim left.vals rm5 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ false).cutZ true).cutZ false) := by
  exact checked (.x (.leaf 6) (.leaf 3)) (by decide +kernel)

theorem scan_0579 : Covers (claim left.vals rm5 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ false).cutZ true).cutZ true) := by
  exact checked (.x (.x (.leaf 6) (.leaf 3)) (.leaf 3)) (by decide +kernel)

end Spencer.Legendre.P15
