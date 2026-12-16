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

theorem scan_0317 : Covers (claim left.vals rm2 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0318 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ true).cutZ true) := by
  exact checked (.x (.leaf 5) (.z (.leaf 4) (.leaf 5))) (by decide +kernel)

theorem scan_0319 : Covers (claim left.vals rm2 .regular .middle) (((leftRect.cutX true).cutX true).cutZ true) := by
  exact checked (.x (.leaf 3) (.z (.leaf 5) (.leaf 3))) (by decide +kernel)

theorem scan_0320 : Covers (claim left.vals rm3 .regular .middle) ((((leftRect.cutX false).cutX false).cutZ false).cutZ false) := by
  exact checked (.z (.x (.x (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 2)) (by decide +kernel)

theorem scan_0321 : Covers (claim left.vals rm3 .regular .middle) ((((leftRect.cutX false).cutX false).cutZ false).cutZ true) := by
  exact checked (.x (.x (.leaf 0) (.leaf 2)) (.leaf 2)) (by decide +kernel)

theorem scan_0322 : Covers (claim left.vals rm3 .regular .middle) (((leftRect.cutX false).cutX false).cutZ true) := by
  exact checked (.x (.leaf 0) (.leaf 2)) (by decide +kernel)

end Spencer.Legendre.P15
