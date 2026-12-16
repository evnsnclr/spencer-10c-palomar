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

theorem scan_0086 : Covers (claim left.vals rhigh .regular .high) (((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX true).cutZ false).cutX false).cutZ false) := by
  exact checked (.x (.leaf 0) (.leaf 1)) (by decide +kernel)

theorem scan_0087 : Covers (claim left.vals rhigh .regular .high) (((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX true).cutZ false).cutX false).cutZ true) := by
  exact checked (.x (.z (.x (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0088 : Covers (claim left.vals rhigh .regular .high) ((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX true).cutZ false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0089 : Covers (claim left.vals rhigh .regular .high) (((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0090 : Covers (claim left.vals rhigh .regular .high) (((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0091 : Covers (claim left.vals rhigh .regular .high) (((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0092 : Covers (claim left.vals rhigh .regular .high) (((leftRect.cutX false).cutX true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0093 : Covers (claim left.vals rhigh .regular .high) (leftRect.cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0094 : Covers (claim left.vals rm0 .regular .middle) (((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0095 : Covers (claim left.vals rm0 .regular .middle) ((((((leftRect.cutX false).cutX false).cutZ false).cutZ false).cutZ true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
