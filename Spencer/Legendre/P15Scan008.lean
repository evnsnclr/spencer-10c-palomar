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

theorem scan_0058 : Covers (rank left.vals.W left.R left.H rhigh .high) leftRect := by
  exact checked (.x (.x (.x (.leaf 0) (.leaf 0)) (.leaf 0)) (.leaf 0)) (by decide +kernel)

theorem scan_0059 : Covers (claim left.vals rlow .regular .low) leftRect := by
  exact checked (.x (.leaf 0) (.leaf 0)) (by decide +kernel)

theorem scan_0060 : Covers (claim left.vals rhigh .regular .high) ((leftRect.cutX false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0061 : Covers (claim left.vals rhigh .regular .high) (((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0062 : Covers (claim left.vals rhigh .regular .high) ((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0063 : Covers (claim left.vals rhigh .regular .high) (((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX true).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0064 : Covers (claim left.vals rhigh .regular .high) ((((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX true).cutX true).cutZ true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0065 : Covers (claim left.vals rhigh .regular .high) (((((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX true).cutX true).cutZ true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0066 : Covers (claim left.vals rhigh .regular .high) ((((((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0067 : Covers (claim left.vals rhigh .regular .high) (((((((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX true).cutX true).cutZ true).cutZ true).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
