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

theorem scan_0764 : Covers (claim right rm5 .regular .middle) (((((rightRect.cutX false).cutX false).cutZ true).cutZ false).cutX false) := by
  exact checked (.z (.x (.leaf 3) (.leaf 5)) (.leaf 5)) (by decide +kernel)

theorem scan_0765 : Covers (claim right rm5 .regular .middle) (((((rightRect.cutX false).cutX false).cutZ true).cutZ false).cutX true) := by
  exact checked (.x (.leaf 5) (.leaf 4)) (by decide +kernel)

theorem scan_0766 : Covers (claim right rm5 .regular .middle) ((((rightRect.cutX false).cutX false).cutZ true).cutZ true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0767 : Covers (claim right rm5 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0768 : Covers (claim right rm5 .regular .middle) (((((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutX false).cutX false).cutZ true).cutX false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0769 : Covers (claim right rm5 .regular .middle) (((((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutX false).cutX false).cutZ true).cutX false).cutZ true) := by
  exact checked (.x (.leaf 3) (.z (.leaf 3) (.x (.leaf 3) (.leaf 5)))) (by decide +kernel)

theorem scan_0770 : Covers (claim right rm5 .regular .middle) ((((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutX false).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 3) (.leaf 5)) (by decide +kernel)

theorem scan_0771 : Covers (claim right rm5 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ false).cutZ false).cutX false).cutX true).cutZ false) := by
  exact checked (.x (.leaf 3) (.leaf 5)) (by decide +kernel)

end Spencer.Legendre.P15
