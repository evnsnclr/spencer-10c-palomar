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

theorem scan_0371 : Covers (claim left.vals rm3 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX true).cutZ false).cutX true) := by
  exact checked (.x (.z (.leaf 4) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0372 : Covers (claim left.vals rm3 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0373 : Covers (claim left.vals rm3 .regular .middle) (((((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ false).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.x (.z (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 5)) (by decide +kernel)

theorem scan_0374 : Covers (claim left.vals rm3 .regular .middle) ((((((leftRect.cutX true).cutX true).cutZ false).cutZ true).cutX true).cutZ true) := by
  exact checked (.x (.leaf 3) (.leaf 5)) (by decide +kernel)

theorem scan_0375 : Covers (claim left.vals rm3 .regular .middle) (((leftRect.cutX true).cutX true).cutZ true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0376 : Covers (claim left.vals rm4 .regular .middle) (((leftRect.cutX false).cutX false).cutZ false) := by
  exact checked (.z (.leaf 0) (.x (.leaf 2) (.leaf 0))) (by decide +kernel)

theorem scan_0377 : Covers (claim left.vals rm4 .regular .middle) ((((leftRect.cutX false).cutX false).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
