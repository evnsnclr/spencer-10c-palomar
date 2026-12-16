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

theorem scan_0695 : Covers (claim right rm1 .regular .middle) (((((rightRect.cutX false).cutX false).cutZ true).cutZ false).cutX false) := by
  exact checked (.x (.z (.x (.leaf 3) (.leaf 5)) (.leaf 5)) (.leaf 5)) (by decide +kernel)

theorem scan_0696 : Covers (claim right rm1 .regular .middle) (((((rightRect.cutX false).cutX false).cutZ true).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0697 : Covers (claim right rm1 .regular .middle) ((((rightRect.cutX false).cutX false).cutZ true).cutZ true) := by
  exact checked (.x (.leaf 5) (.leaf 4)) (by decide +kernel)

theorem scan_0698 : Covers (claim right rm1 .regular .middle) ((rightRect.cutX false).cutX true) := by
  exact checked (.z (.z (.leaf 5) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0699 : Covers (claim right rm1 .regular .middle) (rightRect.cutX true) := by
  exact checked (.x (.z (.z (.leaf 5) (.leaf 4)) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0700 : Covers (claim right rm2 .regular .middle) (((rightRect.cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 4) (by decide +kernel)

end Spencer.Legendre.P15
