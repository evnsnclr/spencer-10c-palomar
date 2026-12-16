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

theorem scan_0068 : Covers (claim left.vals rhigh .regular .high) (((((((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.leaf 0) (.x (.leaf 0) (.z (.leaf 0) (.leaf 1)))) (by decide +kernel)

theorem scan_0069 : Covers (claim left.vals rhigh .regular .high) (((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ false).cutX false) := by
  exact checked (.x (.leaf 0) (.z (.leaf 0) (.x (.leaf 0) (.leaf 1)))) (by decide +kernel)

theorem scan_0070 : Covers (claim left.vals rhigh .regular .high) (((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0071 : Covers (claim left.vals rhigh .regular .high) ((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0072 : Covers (claim left.vals rhigh .regular .high) (((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ false).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0073 : Covers (claim left.vals rhigh .regular .high) ((((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0074 : Covers (claim left.vals rhigh .regular .high) (((((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
