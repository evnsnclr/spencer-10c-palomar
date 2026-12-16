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

theorem scan_0330 : Covers (claim left.vals rm3 .regular .middle) ((((((leftRect.cutX true).cutX false).cutX false).cutZ false).cutZ true).cutX false) := by
  exact checked (.z (.x (.leaf 2) (.z (.leaf 1) (.leaf 2))) (.leaf 2)) (by decide +kernel)

theorem scan_0331 : Covers (claim left.vals rm3 .regular .middle) (((((((leftRect.cutX true).cutX false).cutX false).cutZ false).cutZ true).cutX true).cutZ false) := by
  exact checked (.x (.leaf 6) (.z (.leaf 6) (.leaf 6))) (by decide +kernel)

theorem scan_0332 : Covers (claim left.vals rm3 .regular .middle) (((((((leftRect.cutX true).cutX false).cutX false).cutZ false).cutZ true).cutX true).cutZ true) := by
  exact checked (.x (.z (.leaf 1) (.leaf 2)) (.leaf 6)) (by decide +kernel)

theorem scan_0333 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX true).cutX false).cutX false).cutZ true).cutX false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0334 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX true).cutX false).cutX false).cutZ true).cutX true) := by
  exact checked (.x (.leaf 2) (.z (.z (.leaf 1) (.leaf 2)) (.leaf 2))) (by decide +kernel)

theorem scan_0335 : Covers (claim left.vals rm3 .regular .middle) ((((((leftRect.cutX true).cutX false).cutX true).cutZ false).cutZ false).cutX false) := by
  exact checked (.leaf 6) (by decide +kernel)

end Spencer.Legendre.P15
