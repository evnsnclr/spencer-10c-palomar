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

theorem scan_0635 : Covers (claim left.vals rm7 .regular .middle) ((leftRect.cutX true).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0636 : Covers (claim left.vals rm8 .regular .middle) (((leftRect.cutX false).cutX false).cutZ false) := by
  exact checked (.x (.z (.leaf 2) (.leaf 0)) (.leaf 2)) (by decide +kernel)

theorem scan_0637 : Covers (claim left.vals rm8 .regular .middle) ((((leftRect.cutX false).cutX false).cutZ true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0638 : Covers (claim left.vals rm8 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ true).cutZ true).cutZ false).cutX false) := by
  exact checked (.z (.leaf 2) (.x (.leaf 1) (.z (.leaf 2) (.leaf 1)))) (by decide +kernel)

theorem scan_0639 : Covers (claim left.vals rm8 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ true).cutZ true).cutZ false).cutX true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0640 : Covers (claim left.vals rm8 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ true).cutZ true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0641 : Covers (claim left.vals rm8 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0642 : Covers (claim left.vals rm8 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutX false).cutZ true) := by
  exact checked (.z (.leaf 2) (.z (.x (.leaf 2) (.leaf 1)) (.leaf 1))) (by decide +kernel)

end Spencer.Legendre.P15
