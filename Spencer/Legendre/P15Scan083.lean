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

theorem scan_0601 : Covers (claim left.vals rm6 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutX false) := by
  exact checked (.x (.z (.leaf 1) (.leaf 2)) (.leaf 6)) (by decide +kernel)

theorem scan_0602 : Covers (claim left.vals rm6 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutX true).cutZ false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0603 : Covers (claim left.vals rm6 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutX true).cutZ true).cutX false) := by
  exact checked (.x (.leaf 6) (.z (.leaf 6) (.leaf 6))) (by decide +kernel)

theorem scan_0604 : Covers (claim left.vals rm6 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.leaf 6) (.leaf 6)) (by decide +kernel)

theorem scan_0605 : Covers (claim left.vals rm6 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 6) (.leaf 6)) (by decide +kernel)

theorem scan_0606 : Covers (claim left.vals rm6 .regular .middle) (((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0607 : Covers (claim left.vals rm6 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX false).cutZ false).cutX false) := by
  exact checked (.x (.z (.x (.leaf 2) (.leaf 6)) (.leaf 2)) (.leaf 6)) (by decide +kernel)

end Spencer.Legendre.P15
