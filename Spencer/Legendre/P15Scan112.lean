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

theorem scan_0799 : Covers (claim right rm6 .regular .middle) (((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutX false).cutX false).cutZ true).cutX false) := by
  exact checked (.x (.leaf 3) (.z (.leaf 3) (.leaf 3))) (by decide +kernel)

theorem scan_0800 : Covers (claim right rm6 .regular .middle) (((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutX false).cutX false).cutZ true).cutX true) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0801 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutX false).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0802 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutX true).cutZ false) := by
  exact checked (.x (.leaf 3) (.x (.leaf 3) (.z (.leaf 3) (.leaf 5)))) (by decide +kernel)

theorem scan_0803 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutX true).cutZ true) := by
  exact checked (.x (.x (.leaf 3) (.z (.leaf 3) (.leaf 5))) (.leaf 5)) (by decide +kernel)

theorem scan_0804 : Covers (claim right rm6 .regular .middle) ((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ true).cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 3) (by decide +kernel)

end Spencer.Legendre.P15
