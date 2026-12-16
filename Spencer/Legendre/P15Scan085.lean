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

theorem scan_0617 : Covers (claim left.vals rm6 .regular .middle) ((((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutZ true).cutZ true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0618 : Covers (claim left.vals rm6 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutZ true).cutZ true).cutX false).cutZ false).cutZ false).cutX false) := by
  exact checked (.x (.z (.x (.leaf 5) (.leaf 4)) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0619 : Covers (claim left.vals rm6 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutZ true).cutZ true).cutX false).cutZ false).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0620 : Covers (claim left.vals rm6 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ true).cutZ true).cutX false).cutZ false).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0621 : Covers (claim left.vals rm6 .regular .middle) ((((((leftRect.cutX true).cutX false).cutZ true).cutZ true).cutX false).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0622 : Covers (claim left.vals rm6 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ true).cutZ true).cutX true) := by
  exact checked (.z (.z (.leaf 5) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0623 : Covers (claim left.vals rm6 .regular .middle) ((leftRect.cutX true).cutX true) := by
  exact checked (.z (.leaf 3) (.z (.z (.leaf 3) (.leaf 5)) (.leaf 5))) (by decide +kernel)

theorem scan_0624 : Covers (claim left.vals rm7 .regular .middle) (((leftRect.cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

end Spencer.Legendre.P15
