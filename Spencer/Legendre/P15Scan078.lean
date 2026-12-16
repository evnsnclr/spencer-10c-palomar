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

theorem scan_0562 : Covers (claim left.vals rm5 .regular .middle) ((((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ false) := by
  exact checked (.x (.leaf 2) (.z (.leaf 2) (.leaf 6))) (by decide +kernel)

theorem scan_0563 : Covers (claim left.vals rm5 .regular .middle) ((((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ true) := by
  exact checked (.x (.z (.leaf 2) (.leaf 6)) (.leaf 6)) (by decide +kernel)

theorem scan_0564 : Covers (claim left.vals rm5 .regular .middle) (((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0565 : Covers (claim left.vals rm5 .regular .middle) ((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0566 : Covers (claim left.vals rm5 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0567 : Covers (claim left.vals rm5 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0568 : Covers (claim left.vals rm5 .regular .middle) ((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ false).cutX false).cutX false) := by
  exact checked (.z (.z (.x (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0569 : Covers (claim left.vals rm5 .regular .middle) ((((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ false).cutX false).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0570 : Covers (claim left.vals rm5 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ false).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

end Spencer.Legendre.P15
