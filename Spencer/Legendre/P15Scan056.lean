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

theorem scan_0378 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.x (.leaf 0) (.leaf 2)) (by decide +kernel)

theorem scan_0379 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0380 : Covers (claim left.vals rm4 .regular .middle) (((((((leftRect.cutX false).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0381 : Covers (claim left.vals rm4 .regular .middle) (((((((leftRect.cutX false).cutX false).cutZ true).cutX true).cutZ true).cutX true).cutX true) := by
  exact checked (.z (.z (.leaf 2) (.x (.leaf 0) (.leaf 2))) (.leaf 0)) (by decide +kernel)

theorem scan_0382 : Covers (claim left.vals rm4 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX false) := by
  exact checked (.z (.leaf 0) (.z (.leaf 0) (.leaf 2))) (by decide +kernel)

theorem scan_0383 : Covers (claim left.vals rm4 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0384 : Covers (claim left.vals rm4 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ true).cutZ false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0385 : Covers (claim left.vals rm4 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ true).cutZ false).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0386 : Covers (claim left.vals rm4 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true).cutZ true).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
