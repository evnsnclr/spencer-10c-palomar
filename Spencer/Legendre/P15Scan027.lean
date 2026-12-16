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

theorem scan_0189 : Covers (claim left.vals rm1 .regular .middle) (((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0190 : Covers (claim left.vals rm1 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutZ false).cutX false) := by
  exact checked (.z (.leaf 1) (.x (.leaf 1) (.leaf 1))) (by decide +kernel)

theorem scan_0191 : Covers (claim left.vals rm1 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutZ false).cutX true) := by
  exact checked (.z (.z (.leaf 1) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0192 : Covers (claim left.vals rm1 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutZ true).cutX false) := by
  exact checked (.z (.x (.z (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0193 : Covers (claim left.vals rm1 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0194 : Covers (claim left.vals rm1 .regular .middle) ((((leftRect.cutX false).cutX true).cutX true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0195 : Covers (claim left.vals rm1 .regular .middle) (((((leftRect.cutX true).cutX false).cutX false).cutZ false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
