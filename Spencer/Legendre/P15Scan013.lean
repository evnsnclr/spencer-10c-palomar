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

theorem scan_0096 : Covers (claim left.vals rm0 .regular .middle) (((((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutZ true).cutX false).cutX false).cutZ false) := by
  exact checked (.x (.z (.leaf 0) (.leaf 2)) (.leaf 0)) (by decide +kernel)

theorem scan_0097 : Covers (claim left.vals rm0 .regular .middle) (((((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutZ true).cutX false).cutX false).cutZ true) := by
  exact checked (.x (.leaf 2) (.x (.leaf 2) (.z (.leaf 0) (.leaf 2)))) (by decide +kernel)

theorem scan_0098 : Covers (claim left.vals rm0 .regular .middle) ((((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutZ true).cutX false).cutX true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0099 : Covers (claim left.vals rm0 .regular .middle) (((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutZ true).cutX true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0100 : Covers (claim left.vals rm0 .regular .middle) ((((((((leftRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutZ false).cutX false).cutZ false) := by
  exact checked (.z (.x (.leaf 1) (.x (.leaf 1) (.leaf 2))) (.leaf 1)) (by decide +kernel)

theorem scan_0101 : Covers (claim left.vals rm0 .regular .middle) ((((((((leftRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutZ false).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
