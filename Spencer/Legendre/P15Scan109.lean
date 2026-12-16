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

theorem scan_0777 : Covers (claim right rm5 .regular .middle) (((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ false).cutX false).cutX false).cutX true) := by
  exact checked (.z (.x (.leaf 5) (.z (.leaf 5) (.leaf 4))) (.leaf 4)) (by decide +kernel)

theorem scan_0778 : Covers (claim right rm5 .regular .middle) ((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ false).cutX false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0779 : Covers (claim right rm5 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0780 : Covers (claim right rm5 .regular .middle) ((((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ true).cutX false).cutX false).cutX false).cutX false) := by
  exact checked (.z (.x (.leaf 5) (.z (.leaf 5) (.leaf 4))) (.leaf 4)) (by decide +kernel)

theorem scan_0781 : Covers (claim right rm5 .regular .middle) ((((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ true).cutX false).cutX false).cutX false).cutX true) := by
  exact checked (.z (.leaf 4) (.leaf 4)) (by decide +kernel)

theorem scan_0782 : Covers (claim right rm5 .regular .middle) (((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ true).cutX false).cutX false).cutX true) := by
  exact checked (.z (.leaf 4) (.leaf 4)) (by decide +kernel)

theorem scan_0783 : Covers (claim right rm5 .regular .middle) ((((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ true).cutX false).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0784 : Covers (claim right rm5 .regular .middle) (((((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ false).cutZ true).cutX true) := by
  exact checked (.leaf 4) (by decide +kernel)

end Spencer.Legendre.P15
