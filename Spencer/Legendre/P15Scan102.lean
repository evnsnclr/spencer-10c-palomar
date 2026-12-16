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

theorem scan_0732 : Covers (claim right rm4 .regular .middle) ((((rightRect.cutX false).cutX false).cutZ true).cutZ false) := by
  exact checked (.x (.leaf 3) (.z (.x (.leaf 3) (.leaf 5)) (.leaf 3))) (by decide +kernel)

theorem scan_0733 : Covers (claim right rm4 .regular .middle) ((((rightRect.cutX false).cutX false).cutZ true).cutZ true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0734 : Covers (claim right rm4 .regular .middle) ((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutZ false).cutX false) := by
  exact checked (.x (.z (.x (.leaf 5) (.leaf 4)) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0735 : Covers (claim right rm4 .regular .middle) ((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0736 : Covers (claim right rm4 .regular .middle) (((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0737 : Covers (claim right rm4 .regular .middle) ((((rightRect.cutX false).cutX true).cutZ false).cutZ true) := by
  exact checked (.z (.leaf 4) (.leaf 4)) (by decide +kernel)

theorem scan_0738 : Covers (claim right rm4 .regular .middle) (((((rightRect.cutX false).cutX true).cutZ true).cutZ false).cutZ false) := by
  exact checked (.z (.leaf 4) (.x (.leaf 5) (.leaf 4))) (by decide +kernel)

end Spencer.Legendre.P15
