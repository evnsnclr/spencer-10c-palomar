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

theorem scan_0721 : Covers (claim right rm4 .regular .middle) ((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ false).cutX true).cutZ true).cutX false) := by
  exact checked (.z (.leaf 5) (.x (.z (.leaf 5) (.leaf 4)) (.leaf 4))) (by decide +kernel)

theorem scan_0722 : Covers (claim right rm4 .regular .middle) ((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ false).cutX true).cutZ true).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0723 : Covers (claim right rm4 .regular .middle) (((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ false).cutX false).cutZ false) := by
  exact checked (.x (.z (.leaf 3) (.leaf 3)) (.x (.leaf 3) (.leaf 5))) (by decide +kernel)

theorem scan_0724 : Covers (claim right rm4 .regular .middle) (((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ false).cutX false).cutZ true) := by
  exact checked (.x (.leaf 3) (.x (.z (.leaf 3) (.leaf 3)) (.leaf 5))) (by decide +kernel)

theorem scan_0725 : Covers (claim right rm4 .regular .middle) (((((((((rightRect.cutX false).cutX false).cutZ false).cutX true).cutZ true).cutX false).cutZ false).cutX true).cutX false) := by
  exact checked (.z (.leaf 5) (.leaf 5)) (by decide +kernel)

end Spencer.Legendre.P15
