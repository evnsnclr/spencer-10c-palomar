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

theorem scan_0336 : Covers (claim left.vals rm3 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutX true).cutZ false).cutZ false).cutX true).cutZ false).cutZ false) := by
  exact checked (.x (.z (.leaf 5) (.leaf 3)) (.leaf 5)) (by decide +kernel)

theorem scan_0337 : Covers (claim left.vals rm3 .regular .middle) ((((((((leftRect.cutX true).cutX false).cutX true).cutZ false).cutZ false).cutX true).cutZ false).cutZ true) := by
  exact checked (.x (.leaf 3) (.x (.leaf 3) (.z (.leaf 5) (.leaf 3)))) (by decide +kernel)

theorem scan_0338 : Covers (claim left.vals rm3 .regular .middle) (((((((leftRect.cutX true).cutX false).cutX true).cutZ false).cutZ false).cutX true).cutZ true) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0339 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX true).cutX false).cutX true).cutZ false).cutZ true) := by
  exact checked (.x (.z (.leaf 6) (.leaf 6)) (.leaf 3)) (by decide +kernel)

theorem scan_0340 : Covers (claim left.vals rm3 .regular .middle) ((((leftRect.cutX true).cutX false).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

end Spencer.Legendre.P15
