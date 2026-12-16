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

theorem scan_0364 : Covers (claim left.vals rm3 .regular .middle) (((((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false).cutZ false).cutX false).cutX false) := by
  exact checked (.z (.x (.leaf 5) (.leaf 4)) (.leaf 5)) (by decide +kernel)

theorem scan_0365 : Covers (claim left.vals rm3 .regular .middle) (((((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false).cutZ false).cutX false).cutX true) := by
  exact checked (.z (.leaf 4) (.leaf 5)) (by decide +kernel)

theorem scan_0366 : Covers (claim left.vals rm3 .regular .middle) ((((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0367 : Covers (claim left.vals rm3 .regular .middle) (((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ false).cutZ true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0368 : Covers (claim left.vals rm3 .regular .middle) ((((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX false).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0369 : Covers (claim left.vals rm3 .regular .middle) ((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX false).cutZ true) := by
  exact checked (.x (.x (.leaf 3) (.x (.leaf 3) (.leaf 5))) (.leaf 5)) (by decide +kernel)

theorem scan_0370 : Covers (claim left.vals rm3 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX false) := by
  exact checked (.z (.leaf 4) (.x (.leaf 5) (.leaf 4))) (by decide +kernel)

end Spencer.Legendre.P15
