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

theorem scan_0588 : Covers (claim left.vals rm6 .regular .middle) (((((leftRect.cutX false).cutX false).cutX false).cutZ false).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0589 : Covers (claim left.vals rm6 .regular .middle) (((((leftRect.cutX false).cutX false).cutX false).cutZ true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0590 : Covers (claim left.vals rm6 .regular .middle) ((((((leftRect.cutX false).cutX false).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.z (.x (.leaf 1) (.z (.leaf 2) (.leaf 1))) (.leaf 1)) (by decide +kernel)

theorem scan_0591 : Covers (claim left.vals rm6 .regular .middle) ((((((leftRect.cutX false).cutX false).cutX false).cutZ true).cutX true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0592 : Covers (claim left.vals rm6 .regular .middle) ((((leftRect.cutX false).cutX false).cutX true).cutZ false) := by
  exact checked (.z (.z (.leaf 1) (.leaf 2)) (.leaf 0)) (by decide +kernel)

theorem scan_0593 : Covers (claim left.vals rm6 .regular .middle) (((((leftRect.cutX false).cutX false).cutX true).cutZ true).cutZ false) := by
  exact checked (.x (.z (.leaf 2) (.x (.leaf 1) (.leaf 2))) (.leaf 2)) (by decide +kernel)

end Spencer.Legendre.P15
