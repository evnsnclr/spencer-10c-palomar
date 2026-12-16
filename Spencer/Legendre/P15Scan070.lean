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

theorem scan_0503 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ true).cutZ true).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0504 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0505 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0506 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutX false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0507 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutX false).cutZ true).cutX false) := by
  exact checked (.x (.leaf 3) (.z (.leaf 3) (.leaf 3))) (by decide +kernel)

theorem scan_0508 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0509 : Covers (claim left.vals rm4 .regular .middle) (((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0510 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0511 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutZ false).cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0512 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutZ false).cutX true) := by
  exact checked (.x (.leaf 3) (.x (.z (.leaf 3) (.leaf 3)) (.leaf 3))) (by decide +kernel)

end Spencer.Legendre.P15
