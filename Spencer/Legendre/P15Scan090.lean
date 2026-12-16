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

theorem scan_0652 : Covers (claim left.vals rm9 .regular .middle) ((((((((leftRect.cutX false).cutX false).cutZ false).cutX true).cutX true).cutX true).cutZ false).cutX false) := by
  exact checked (.z (.z (.x (.leaf 0) (.leaf 2)) (.leaf 0)) (.leaf 0)) (by decide +kernel)

theorem scan_0653 : Covers (claim left.vals rm9 .regular .middle) (((((((((((leftRect.cutX false).cutX false).cutZ false).cutX true).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ false).cutX false) := by
  exact checked (.z (.z (.leaf 1) (.leaf 2)) (.leaf 2)) (by decide +kernel)

theorem scan_0654 : Covers (claim left.vals rm9 .regular .middle) (((((((((((leftRect.cutX false).cutX false).cutZ false).cutX true).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ false).cutX true) := by
  exact checked (.z (.leaf 1) (.leaf 2)) (by decide +kernel)

theorem scan_0655 : Covers (claim left.vals rm9 .regular .middle) ((((((((((leftRect.cutX false).cutX false).cutZ false).cutX true).cutX true).cutX true).cutZ false).cutX true).cutZ false).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0656 : Covers (claim left.vals rm9 .regular .middle) (((((((((leftRect.cutX false).cutX false).cutZ false).cutX true).cutX true).cutX true).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0657 : Covers (claim left.vals rm9 .regular .middle) (((((((leftRect.cutX false).cutX false).cutZ false).cutX true).cutX true).cutX true).cutZ true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0658 : Covers (claim left.vals rm9 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ true).cutZ false).cutZ false) := by
  exact checked (.z (.leaf 0) (.x (.z (.leaf 0) (.leaf 2)) (.leaf 0))) (by decide +kernel)

end Spencer.Legendre.P15
