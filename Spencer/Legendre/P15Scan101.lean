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

theorem scan_0726 : Covers (claim right rm4 .regular .middle) ((((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ false).cutX true).cutX true).cutZ false) := by
  exact checked (.z (.x (.z (.leaf 5) (.leaf 4)) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0727 : Covers (claim right rm4 .regular .middle) ((((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ false).cutX true).cutX true).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0728 : Covers (claim right rm4 .regular .middle) (((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0729 : Covers (claim right rm4 .regular .middle) ((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false).cutX false) := by
  exact checked (.z (.z (.leaf 4) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0730 : Covers (claim right rm4 .regular .middle) ((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ false).cutX true) := by
  exact checked (.z (.leaf 4) (.leaf 4)) (by decide +kernel)

theorem scan_0731 : Covers (claim right rm4 .regular .middle) (((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX true).cutZ true) := by
  exact checked (.z (.leaf 4) (.x (.leaf 5) (.leaf 4))) (by decide +kernel)

end Spencer.Legendre.P15
