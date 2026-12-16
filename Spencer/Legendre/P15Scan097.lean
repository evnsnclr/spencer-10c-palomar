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

theorem scan_0701 : Covers (claim right rm2 .regular .middle) (((((rightRect.cutX false).cutX false).cutZ true).cutZ false).cutZ false) := by
  exact checked (.x (.x (.z (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0702 : Covers (claim right rm2 .regular .middle) (((((rightRect.cutX false).cutX false).cutZ true).cutZ false).cutZ true) := by
  exact checked (.x (.x (.leaf 5) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0703 : Covers (claim right rm2 .regular .middle) ((((rightRect.cutX false).cutX false).cutZ true).cutZ true) := by
  exact checked (.x (.leaf 5) (.leaf 4)) (by decide +kernel)

theorem scan_0704 : Covers (claim right rm2 .regular .middle) ((rightRect.cutX false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0705 : Covers (claim right rm2 .regular .middle) (rightRect.cutX true) := by
  exact checked (.x (.leaf 4) (.leaf 4)) (by decide +kernel)

theorem scan_0706 : Covers (claim right rm3 .regular .middle) ((((rightRect.cutX false).cutX false).cutZ false).cutZ false) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0707 : Covers (claim right rm3 .regular .middle) ((((((rightRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutX false) := by
  exact checked (.z (.leaf 4) (.x (.leaf 5) (.leaf 4))) (by decide +kernel)

end Spencer.Legendre.P15
