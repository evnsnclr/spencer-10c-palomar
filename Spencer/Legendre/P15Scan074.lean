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

theorem scan_0533 : Covers (claim left.vals rm5 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ false).cutX true).cutX true).cutZ false).cutX true) := by
  exact checked (.z (.x (.leaf 0) (.leaf 2)) (.leaf 2)) (by decide +kernel)

theorem scan_0534 : Covers (claim left.vals rm5 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ false).cutX true).cutX true).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0535 : Covers (claim left.vals rm5 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0536 : Covers (claim left.vals rm5 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0537 : Covers (claim left.vals rm5 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0538 : Covers (claim left.vals rm5 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0539 : Covers (claim left.vals rm5 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0540 : Covers (claim left.vals rm5 .regular .middle) ((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0541 : Covers (claim left.vals rm5 .regular .middle) (((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false) := by
  exact checked (.z (.leaf 0) (.leaf 2)) (by decide +kernel)

theorem scan_0542 : Covers (claim left.vals rm5 .regular .middle) (((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.x (.leaf 2) (.leaf 6))) (by decide +kernel)

theorem scan_0543 : Covers (claim left.vals rm5 .regular .middle) ((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

end Spencer.Legendre.P15
