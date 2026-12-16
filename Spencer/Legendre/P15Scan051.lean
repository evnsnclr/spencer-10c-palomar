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

theorem scan_0341 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ false) := by
  exact checked (.x (.x (.leaf 5) (.x (.leaf 5) (.leaf 4))) (.leaf 4)) (by decide +kernel)

theorem scan_0342 : Covers (claim left.vals rm3 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutX false).cutZ false) := by
  exact checked (.x (.leaf 3) (.z (.leaf 5) (.x (.leaf 3) (.leaf 5)))) (by decide +kernel)

theorem scan_0343 : Covers (claim left.vals rm3 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutX false).cutZ true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0344 : Covers (claim left.vals rm3 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutX true).cutZ false) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0345 : Covers (claim left.vals rm3 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.leaf 5) (.x (.leaf 3) (.z (.leaf 5) (.leaf 3)))) (by decide +kernel)

theorem scan_0346 : Covers (claim left.vals rm3 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0347 : Covers (claim left.vals rm3 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutX false).cutZ false) := by
  exact checked (.leaf 4) (by decide +kernel)

end Spencer.Legendre.P15
