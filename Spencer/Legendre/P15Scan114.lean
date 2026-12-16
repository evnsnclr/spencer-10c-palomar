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

theorem scan_0809 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ true).cutZ false).cutZ false).cutZ false).cutX false) := by
  exact checked (.x (.x (.leaf 5) (.z (.leaf 5) (.leaf 4))) (.leaf 4)) (by decide +kernel)

theorem scan_0810 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ true).cutZ false).cutZ false).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0811 : Covers (claim right rm6 .regular .middle) ((((((rightRect.cutX false).cutX true).cutZ true).cutZ false).cutZ false).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0812 : Covers (claim right rm6 .regular .middle) (((((rightRect.cutX false).cutX true).cutZ true).cutZ false).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0813 : Covers (claim right rm6 .regular .middle) ((((rightRect.cutX false).cutX true).cutZ true).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0814 : Covers (claim right rm6 .regular .middle) (((((rightRect.cutX true).cutX false).cutZ false).cutZ false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0815 : Covers (claim right rm6 .regular .middle) ((((((rightRect.cutX true).cutX false).cutZ false).cutZ false).cutZ true).cutZ false) := by
  exact checked (.x (.leaf 3) (.z (.leaf 3) (.x (.leaf 3) (.leaf 5)))) (by decide +kernel)

theorem scan_0816 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX true).cutX false).cutZ false).cutZ false).cutZ true).cutZ true).cutX false) := by
  exact checked (.z (.leaf 3) (.x (.leaf 3) (.leaf 5))) (by decide +kernel)

end Spencer.Legendre.P15
