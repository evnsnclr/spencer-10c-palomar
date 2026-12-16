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

theorem scan_0608 : Covers (claim left.vals rm6 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX false).cutZ false).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0609 : Covers (claim left.vals rm6 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0610 : Covers (claim left.vals rm6 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.z (.leaf 3) (.leaf 6)) (by decide +kernel)

theorem scan_0611 : Covers (claim left.vals rm6 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX true).cutZ true).cutZ false) := by
  exact checked (.x (.z (.leaf 6) (.leaf 1)) (.z (.leaf 5) (.leaf 1))) (by decide +kernel)

theorem scan_0612 : Covers (claim left.vals rm6 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ true).cutX true).cutZ true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0613 : Covers (claim left.vals rm6 .regular .middle) (((leftRect.cutX true).cutX false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0614 : Covers (claim left.vals rm6 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0615 : Covers (claim left.vals rm6 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutZ true).cutZ false).cutX false) := by
  exact checked (.x (.x (.leaf 3) (.z (.leaf 3) (.leaf 5))) (.leaf 5)) (by decide +kernel)

theorem scan_0616 : Covers (claim left.vals rm6 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutZ true).cutZ false).cutX true) := by
  exact checked (.leaf 5) (by decide +kernel)

end Spencer.Legendre.P15
