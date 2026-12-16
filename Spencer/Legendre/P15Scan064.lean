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

theorem scan_0460 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.leaf 0)) (by decide +kernel)

theorem scan_0461 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.leaf 0)) (by decide +kernel)

theorem scan_0462 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 2) (.leaf 0)) (by decide +kernel)

theorem scan_0463 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.x (.leaf 2) (.leaf 0)) (.leaf 0)) (by decide +kernel)

theorem scan_0464 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0465 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ false).cutX true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0466 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ false).cutX true).cutX true) := by
  exact checked (.z (.leaf 0) (.z (.leaf 0) (.x (.leaf 0) (.leaf 2)))) (by decide +kernel)

theorem scan_0467 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutX false).cutZ false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
