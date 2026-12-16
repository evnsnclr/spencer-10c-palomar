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

theorem scan_0196 : Covers (claim left.vals rm1 .regular .middle) ((((((leftRect.cutX true).cutX false).cutX false).cutZ false).cutZ true).cutZ false) := by
  exact checked (.x (.x (.z (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0197 : Covers (claim left.vals rm1 .regular .middle) ((((((leftRect.cutX true).cutX false).cutX false).cutZ false).cutZ true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0198 : Covers (claim left.vals rm1 .regular .middle) ((((leftRect.cutX true).cutX false).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0199 : Covers (claim left.vals rm1 .regular .middle) (((leftRect.cutX true).cutX false).cutX true) := by
  exact checked (.z (.leaf 1) (.leaf 1)) (by decide +kernel)

theorem scan_0200 : Covers (claim left.vals rm1 .regular .middle) ((((leftRect.cutX true).cutX true).cutZ false).cutZ false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0201 : Covers (claim left.vals rm1 .regular .middle) ((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0202 : Covers (claim left.vals rm1 .regular .middle) (((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ true).cutX false) := by
  exact checked (.x (.leaf 1) (.z (.leaf 6) (.leaf 6))) (by decide +kernel)

end Spencer.Legendre.P15
