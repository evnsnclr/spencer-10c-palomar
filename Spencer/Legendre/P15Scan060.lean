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

theorem scan_0416 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0417 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutZ true) := by
  exact checked (.x (.leaf 0) (.z (.leaf 2) (.x (.leaf 0) (.leaf 2)))) (by decide +kernel)

theorem scan_0418 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 1) (.x (.leaf 2) (.leaf 1))) (by decide +kernel)

theorem scan_0419 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0420 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0421 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0422 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0423 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX false).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0424 : Covers (claim left.vals rm4 .regular .middle) ((((((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX false).cutZ true).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0425 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX false).cutZ true).cutZ true).cutX false).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
