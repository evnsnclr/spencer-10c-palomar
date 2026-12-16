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

theorem scan_0853 : Covers (claim right rm8 .regular .middle) (((((rightRect.cutX true).cutX true).cutX true).cutX true).cutX false) := by
  exact checked (.z (.z (.z (.leaf 5) (.leaf 3)) (.leaf 3)) (.leaf 3)) (by decide +kernel)

theorem scan_0854 : Covers (claim right rm8 .regular .middle) (((((((rightRect.cutX true).cutX true).cutX true).cutX true).cutX true).cutZ false).cutZ false) := by
  exact checked (.z (.leaf 5) (.x (.leaf 3) (.x (.leaf 3) (.leaf 5)))) (by decide +kernel)

theorem scan_0855 : Covers (claim right rm8 .regular .middle) (((((((rightRect.cutX true).cutX true).cutX true).cutX true).cutX true).cutZ false).cutZ true) := by
  exact checked (.x (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0856 : Covers (claim right rm8 .regular .middle) ((((((rightRect.cutX true).cutX true).cutX true).cutX true).cutX true).cutZ true) := by
  exact checked (.x (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0857 : Covers (claim right rm9 .regular .middle) (rightRect.cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0858 : Covers (claim right rm9 .regular .middle) ((rightRect.cutX true).cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

end Spencer.Legendre.P15
