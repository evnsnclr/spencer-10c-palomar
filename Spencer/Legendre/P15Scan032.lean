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

theorem scan_0223 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutZ true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0224 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutZ true).cutZ true) := by
  exact checked (.x (.x (.leaf 2) (.z (.leaf 2) (.leaf 0))) (.leaf 0)) (by decide +kernel)

theorem scan_0225 : Covers (claim left.vals rm2 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ false).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0226 : Covers (claim left.vals rm2 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ false).cutX false).cutZ true).cutX false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0227 : Covers (claim left.vals rm2 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ false).cutX false).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0228 : Covers (claim left.vals rm2 .regular .middle) (((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ false).cutX false).cutZ true).cutX true).cutZ true) := by
  exact checked (.x (.leaf 2) (.z (.leaf 2) (.x (.leaf 2) (.leaf 0)))) (by decide +kernel)

theorem scan_0229 : Covers (claim left.vals rm2 .regular .middle) ((((((((((leftRect.cutX false).cutX true).cutX true).cutZ false).cutZ true).cutX false).cutZ false).cutX true).cutZ false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

end Spencer.Legendre.P15
