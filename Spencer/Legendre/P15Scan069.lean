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

theorem scan_0497 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ false).cutX false).cutZ true) := by
  exact checked (.z (.x (.z (.leaf 6) (.leaf 6)) (.leaf 6)) (.leaf 6)) (by decide +kernel)

theorem scan_0498 : Covers (claim left.vals rm4 .regular .middle) ((((leftRect.cutX true).cutX false).cutZ false).cutX true) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0499 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutX false) := by
  exact checked (.z (.leaf 6) (.x (.leaf 2) (.z (.leaf 1) (.leaf 2)))) (by decide +kernel)

theorem scan_0500 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0501 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX true).cutX false).cutZ true).cutZ true).cutX false).cutZ false) := by
  exact checked (.z (.x (.leaf 0) (.x (.leaf 0) (.leaf 2))) (.leaf 0)) (by decide +kernel)

theorem scan_0502 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX true).cutX false).cutZ true).cutZ true).cutX false).cutZ true) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
