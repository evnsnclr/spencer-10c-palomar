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

theorem scan_0772 : Covers (claim right rm5 .regular .middle) ((((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutX false).cutX true).cutZ true).cutZ false) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0773 : Covers (claim right rm5 .regular .middle) ((((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutX false).cutX true).cutZ true).cutZ true) := by
  exact checked (.x (.z (.leaf 5) (.x (.leaf 5) (.leaf 4))) (.leaf 4)) (by decide +kernel)

theorem scan_0774 : Covers (claim right rm5 .regular .middle) (((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutX true) := by
  exact checked (.z (.x (.leaf 5) (.leaf 4)) (.leaf 4)) (by decide +kernel)

theorem scan_0775 : Covers (claim right rm5 .regular .middle) ((((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ false).cutX false).cutX false).cutX false).cutX false) := by
  exact checked (.z (.x (.leaf 3) (.leaf 5)) (.leaf 5)) (by decide +kernel)

theorem scan_0776 : Covers (claim right rm5 .regular .middle) ((((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ false).cutX false).cutX false).cutX false).cutX true) := by
  exact checked (.z (.leaf 5) (.z (.leaf 5) (.x (.leaf 5) (.leaf 4)))) (by decide +kernel)

end Spencer.Legendre.P15
