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

theorem scan_0080 : Covers (claim left.vals rhigh .regular .high) (((((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutZ false).cutX true).cutZ false).cutX true) := by
  exact checked (.x (.z (.x (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0081 : Covers (claim left.vals rhigh .regular .high) (((((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.x (.z (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0082 : Covers (claim left.vals rhigh .regular .high) (((((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutZ false).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0083 : Covers (claim left.vals rhigh .regular .high) ((((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutZ true).cutX false).cutZ false) := by
  exact checked (.x (.z (.leaf 0) (.x (.leaf 0) (.leaf 1))) (.leaf 1)) (by decide +kernel)

theorem scan_0084 : Covers (claim left.vals rhigh .regular .high) ((((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutZ true).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0085 : Covers (claim left.vals rhigh .regular .high) (((((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false).cutX false).cutZ true).cutZ true).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
