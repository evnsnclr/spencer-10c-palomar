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

theorem scan_0387 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ true).cutZ false).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.x (.leaf 0) (.z (.leaf 0) (.x (.leaf 0) (.leaf 2)))) (by decide +kernel)

theorem scan_0388 : Covers (claim left.vals rm4 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ true).cutZ false).cutX true).cutZ true).cutX true).cutZ true) := by
  exact checked (.x (.z (.leaf 0) (.leaf 2)) (.leaf 2)) (by decide +kernel)

theorem scan_0389 : Covers (claim left.vals rm4 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ true).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0390 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ false) := by
  exact checked (.x (.z (.leaf 2) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0391 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0392 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX false).cutZ true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0393 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX false).cutZ true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
