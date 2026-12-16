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

theorem scan_0208 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutX false) := by
  exact checked (.x (.leaf 2) (.z (.leaf 1) (.x (.leaf 2) (.leaf 1)))) (by decide +kernel)

theorem scan_0209 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0210 : Covers (claim left.vals rm2 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0211 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutX true).cutZ false) := by
  exact checked (.z (.leaf 2) (.x (.leaf 0) (.leaf 2))) (by decide +kernel)

theorem scan_0212 : Covers (claim left.vals rm2 .regular .middle) (((((((leftRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutX true).cutZ true) := by
  exact checked (.x (.leaf 0) (.z (.leaf 2) (.leaf 0))) (by decide +kernel)

theorem scan_0213 : Covers (claim left.vals rm2 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ false).cutZ true).cutX true) := by
  exact checked (.z (.z (.leaf 1) (.leaf 2)) (.leaf 2)) (by decide +kernel)

end Spencer.Legendre.P15
