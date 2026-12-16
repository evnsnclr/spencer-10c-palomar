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

theorem scan_0544 : Covers (claim left.vals rm5 .regular .middle) (((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.x (.z (.leaf 2) (.leaf 6)) (.leaf 3)) (.leaf 6)) (by decide +kernel)

theorem scan_0545 : Covers (claim left.vals rm5 .regular .middle) (((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0546 : Covers (claim left.vals rm5 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutZ false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0547 : Covers (claim left.vals rm5 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutZ false).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0548 : Covers (claim left.vals rm5 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0549 : Covers (claim left.vals rm5 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutZ false).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.x (.leaf 0) (.z (.leaf 0) (.leaf 2))) (.leaf 2)) (by decide +kernel)

theorem scan_0550 : Covers (claim left.vals rm5 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.x (.leaf 0) (.z (.leaf 0) (.x (.leaf 0) (.leaf 2)))) (by decide +kernel)

end Spencer.Legendre.P15
