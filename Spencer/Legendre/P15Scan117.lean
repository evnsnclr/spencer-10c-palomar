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

theorem scan_0828 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutX true) := by
  exact checked (.x (.leaf 4) (.x (.leaf 4) (.leaf 4))) (by decide +kernel)

theorem scan_0829 : Covers (claim right rm6 .regular .middle) (((((rightRect.cutX true).cutX true).cutZ false).cutZ true).cutX false) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0830 : Covers (claim right rm6 .regular .middle) (((((rightRect.cutX true).cutX true).cutZ false).cutZ true).cutX true) := by
  exact checked (.x (.leaf 4) (.x (.leaf 4) (.x (.leaf 4) (.leaf 4)))) (by decide +kernel)

theorem scan_0831 : Covers (claim right rm6 .regular .middle) ((((rightRect.cutX true).cutX true).cutZ true).cutX false) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0832 : Covers (claim right rm6 .regular .middle) ((((rightRect.cutX true).cutX true).cutZ true).cutX true) := by
  exact checked (.x (.leaf 4) (.x (.leaf 4) (.x (.leaf 4) (.leaf 4)))) (by decide +kernel)

theorem scan_0833 : Covers (claim right rm7 .regular .middle) ((rightRect.cutX false).cutX false) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0834 : Covers (claim right rm7 .regular .middle) (((rightRect.cutX false).cutX true).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

end Spencer.Legendre.P15
