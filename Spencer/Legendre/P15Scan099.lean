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

theorem scan_0714 : Covers (claim right rm3 .regular .middle) (rightRect.cutX true) := by
  exact checked (.x (.leaf 4) (.x (.leaf 4) (.leaf 4))) (by decide +kernel)

theorem scan_0715 : Covers (claim right rm4 .regular .middle) (((((rightRect.cutX false).cutX false).cutZ false).cutX false).cutX false) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0716 : Covers (claim right rm4 .regular .middle) ((((((rightRect.cutX false).cutX false).cutZ false).cutX false).cutX true).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0717 : Covers (claim right rm4 .regular .middle) (((((((rightRect.cutX false).cutX false).cutZ false).cutX false).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0718 : Covers (claim right rm4 .regular .middle) (((((((rightRect.cutX false).cutX false).cutZ false).cutX false).cutX true).cutZ true).cutX true) := by
  exact checked (.z (.x (.leaf 3) (.z (.leaf 3) (.leaf 3))) (.leaf 3)) (by decide +kernel)

theorem scan_0719 : Covers (claim right rm4 .regular .middle) ((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ false).cutX false) := by
  exact checked (.z (.leaf 3) (.x (.leaf 3) (.leaf 5))) (by decide +kernel)

theorem scan_0720 : Covers (claim right rm4 .regular .middle) (((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ false).cutX true).cutZ false) := by
  exact checked (.leaf 5) (by decide +kernel)

end Spencer.Legendre.P15
