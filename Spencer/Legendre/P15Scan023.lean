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

theorem scan_0160 : Covers (claim left.vals rm0 .regular .middle) ((((((leftRect.cutX false).cutX true).cutZ false).cutX true).cutZ false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0161 : Covers (claim left.vals rm0 .regular .middle) (((((leftRect.cutX false).cutX true).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0162 : Covers (claim left.vals rm0 .regular .middle) ((((leftRect.cutX false).cutX true).cutZ true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0163 : Covers (claim left.vals rm0 .regular .middle) (((((leftRect.cutX false).cutX true).cutZ true).cutZ true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0164 : Covers (claim left.vals rm0 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutZ true).cutZ true).cutZ true).cutX false).cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0165 : Covers (claim left.vals rm0 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutZ true).cutZ true).cutZ true).cutX false).cutX false).cutX false).cutZ true) := by
  exact checked (.x (.x (.z (.leaf 1) (.leaf 2)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0166 : Covers (claim left.vals rm0 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutZ true).cutZ true).cutZ true).cutX false).cutX false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0167 : Covers (claim left.vals rm0 .regular .middle) (((((((leftRect.cutX false).cutX true).cutZ true).cutZ true).cutZ true).cutX false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0168 : Covers (claim left.vals rm0 .regular .middle) (((((((leftRect.cutX false).cutX true).cutZ true).cutZ true).cutZ true).cutX true).cutX false) := by
  exact checked (.x (.leaf 1) (.z (.leaf 1) (.leaf 2))) (by decide +kernel)

end Spencer.Legendre.P15
