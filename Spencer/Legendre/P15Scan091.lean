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

theorem scan_0659 : Covers (claim left.vals rm9 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ true).cutZ false).cutZ true).cutZ false) := by
  exact checked (.x (.z (.leaf 2) (.x (.leaf 1) (.leaf 2))) (.leaf 0)) (by decide +kernel)

theorem scan_0660 : Covers (claim left.vals rm9 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ true).cutZ false).cutZ true).cutZ true) := by
  exact checked (.x (.x (.leaf 1) (.x (.leaf 1) (.leaf 2))) (.leaf 2)) (by decide +kernel)

theorem scan_0661 : Covers (claim left.vals rm9 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ true).cutZ true).cutX false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0662 : Covers (claim left.vals rm9 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ true).cutZ true).cutX true).cutZ false) := by
  exact checked (.x (.z (.x (.leaf 1) (.leaf 2)) (.leaf 1)) (.leaf 2)) (by decide +kernel)

theorem scan_0663 : Covers (claim left.vals rm9 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ true).cutZ true).cutX true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
