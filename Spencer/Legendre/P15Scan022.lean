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

theorem scan_0150 : Covers (claim left.vals rm0 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutZ false).cutX true).cutZ false).cutX true) := by
  exact checked (.z (.x (.z (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0151 : Covers (claim left.vals rm0 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutZ false).cutX true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0152 : Covers (claim left.vals rm0 .regular .middle) (((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ true).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0153 : Covers (claim left.vals rm0 .regular .middle) ((((((leftRect.cutX false).cutX true).cutZ false).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0154 : Covers (claim left.vals rm0 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ false).cutX false).cutZ false) := by
  exact checked (.x (.z (.x (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0155 : Covers (claim left.vals rm0 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ false).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0156 : Covers (claim left.vals rm0 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0157 : Covers (claim left.vals rm0 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0158 : Covers (claim left.vals rm0 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0159 : Covers (claim left.vals rm0 .regular .middle) (((((((leftRect.cutX false).cutX true).cutZ false).cutX true).cutZ false).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
