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

theorem scan_0708 : Covers (claim right rm3 .regular .middle) ((((((rightRect.cutX false).cutX false).cutZ false).cutZ true).cutX false).cutX true) := by
  exact checked (.z (.x (.leaf 4) (.z (.leaf 4) (.leaf 4))) (.leaf 4)) (by decide +kernel)

theorem scan_0709 : Covers (claim right rm3 .regular .middle) (((((((rightRect.cutX false).cutX false).cutZ false).cutZ true).cutX true).cutZ false).cutX false) := by
  exact checked (.z (.x (.z (.leaf 4) (.leaf 4)) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0710 : Covers (claim right rm3 .regular .middle) (((((((rightRect.cutX false).cutX false).cutZ false).cutZ true).cutX true).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0711 : Covers (claim right rm3 .regular .middle) ((((((rightRect.cutX false).cutX false).cutZ false).cutZ true).cutX true).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0712 : Covers (claim right rm3 .regular .middle) (((rightRect.cutX false).cutX false).cutZ true) := by
  exact checked (.x (.x (.leaf 5) (.z (.leaf 4) (.leaf 5))) (.leaf 4)) (by decide +kernel)

theorem scan_0713 : Covers (claim right rm3 .regular .middle) ((rightRect.cutX false).cutX true) := by
  exact checked (.z (.leaf 4) (.leaf 4)) (by decide +kernel)

end Spencer.Legendre.P15
