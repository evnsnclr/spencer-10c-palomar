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

theorem scan_0823 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX true).cutX true).cutZ false).cutZ false).cutZ false).cutX true).cutX false) := by
  exact checked (.z (.leaf 3) (.z (.leaf 3) (.leaf 5))) (by decide +kernel)

theorem scan_0824 : Covers (claim right rm6 .regular .middle) ((((((((rightRect.cutX true).cutX true).cutZ false).cutZ false).cutZ false).cutX true).cutX true).cutX false) := by
  exact checked (.z (.leaf 3) (.z (.leaf 3) (.leaf 5))) (by decide +kernel)

theorem scan_0825 : Covers (claim right rm6 .regular .middle) ((((((((rightRect.cutX true).cutX true).cutZ false).cutZ false).cutZ false).cutX true).cutX true).cutX true) := by
  exact checked (.z (.leaf 3) (.z (.leaf 3) (.leaf 5))) (by decide +kernel)

theorem scan_0826 : Covers (claim right rm6 .regular .middle) ((((((rightRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX false) := by
  exact checked (.z (.z (.leaf 5) (.x (.leaf 5) (.leaf 4))) (.leaf 4)) (by decide +kernel)

theorem scan_0827 : Covers (claim right rm6 .regular .middle) (((((((rightRect.cutX true).cutX true).cutZ false).cutZ false).cutZ true).cutX true).cutX false) := by
  exact checked (.z (.z (.leaf 5) (.leaf 4)) (.leaf 4)) (by decide +kernel)

end Spencer.Legendre.P15
