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

theorem scan_0127 : Covers (claim left.vals rm0 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0128 : Covers (claim left.vals rm0 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0129 : Covers (claim left.vals rm0 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0130 : Covers (claim left.vals rm0 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.x (.leaf 0) (.z (.leaf 0) (.leaf 2))) (.leaf 2)) (by decide +kernel)

theorem scan_0131 : Covers (claim left.vals rm0 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false).cutX false).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0132 : Covers (claim left.vals rm0 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false).cutX false).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0133 : Covers (claim left.vals rm0 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 0) (.x (.leaf 0) (.z (.leaf 0) (.leaf 2)))) (by decide +kernel)

theorem scan_0134 : Covers (claim left.vals rm0 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
