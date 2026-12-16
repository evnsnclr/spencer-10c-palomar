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

theorem scan_0323 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0324 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutZ false).cutX true) := by
  exact checked (.z (.leaf 1) (.x (.leaf 2) (.z (.leaf 2) (.leaf 2)))) (by decide +kernel)

theorem scan_0325 : Covers (claim left.vals rm3 .regular .middle) ((((leftRect.cutX false).cutX true).cutX false).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0326 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ false) := by
  exact checked (.z (.leaf 1) (.z (.leaf 1) (.leaf 2))) (by decide +kernel)

theorem scan_0327 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true) := by
  exact checked (.z (.leaf 2) (.leaf 2)) (by decide +kernel)

theorem scan_0328 : Covers (claim left.vals rm3 .regular .middle) ((((leftRect.cutX false).cutX true).cutX true).cutZ true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0329 : Covers (claim left.vals rm3 .regular .middle) (((((leftRect.cutX true).cutX false).cutX false).cutZ false).cutZ false) := by
  exact checked (.x (.z (.leaf 6) (.x (.leaf 1) (.leaf 6))) (.leaf 6)) (by decide +kernel)

end Spencer.Legendre.P15
