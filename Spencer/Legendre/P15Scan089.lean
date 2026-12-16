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

theorem scan_0643 : Covers (claim left.vals rm8 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false) := by
  exact checked (.z (.leaf 1) (.x (.leaf 1) (.z (.leaf 6) (.leaf 6)))) (by decide +kernel)

theorem scan_0644 : Covers (claim left.vals rm8 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX true).cutZ false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0645 : Covers (claim left.vals rm8 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.x (.z (.leaf 6) (.leaf 6)) (.leaf 6)) (.leaf 6)) (by decide +kernel)

theorem scan_0646 : Covers (claim left.vals rm8 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0647 : Covers (claim left.vals rm8 .regular .middle) (((leftRect.cutX false).cutX true).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0648 : Covers (claim left.vals rm8 .regular .middle) (leftRect.cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0649 : Covers (claim left.vals rm9 .regular .middle) ((((leftRect.cutX false).cutX false).cutZ false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0650 : Covers (claim left.vals rm9 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ false).cutX true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0651 : Covers (claim left.vals rm9 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ false).cutX true).cutX true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
