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

theorem scan_0404 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0405 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0406 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0407 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false) := by
  exact checked (.z (.leaf 2) (.leaf 0)) (by decide +kernel)

theorem scan_0408 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0409 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0410 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0411 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutZ true) := by
  exact checked (.x (.leaf 0) (.z (.leaf 2) (.z (.leaf 2) (.leaf 0)))) (by decide +kernel)

theorem scan_0412 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0413 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0414 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0415 : Covers (claim left.vals rm4 .regular .middle) (((((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

end Spencer.Legendre.P15
