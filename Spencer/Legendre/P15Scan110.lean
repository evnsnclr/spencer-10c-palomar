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

theorem scan_0785 : Covers (claim right rm5 .regular .middle) (((((rightRect.cutX false).cutX true).cutZ false).cutZ true).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0786 : Covers (claim right rm5 .regular .middle) (((rightRect.cutX false).cutX true).cutZ true) := by
  exact checked (.leaf 4) (by decide +kernel)

theorem scan_0787 : Covers (claim right rm5 .regular .middle) ((rightRect.cutX true).cutX false) := by
  exact checked (.z (.leaf 4) (.leaf 4)) (by decide +kernel)

theorem scan_0788 : Covers (claim right rm5 .regular .middle) (((rightRect.cutX true).cutX true).cutZ false) := by
  exact checked (.x (.leaf 4) (.x (.leaf 4) (.x (.leaf 4) (.leaf 4)))) (by decide +kernel)

theorem scan_0789 : Covers (claim right rm5 .regular .middle) (((rightRect.cutX true).cutX true).cutZ true) := by
  exact checked (.x (.leaf 4) (.leaf 4)) (by decide +kernel)

theorem scan_0790 : Covers (claim right rm6 .regular .middle) ((((rightRect.cutX false).cutX false).cutZ false).cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0791 : Covers (claim right rm6 .regular .middle) ((((rightRect.cutX false).cutX false).cutZ false).cutX true) := by
  exact checked (.z (.leaf 3) (.x (.leaf 3) (.z (.leaf 3) (.leaf 3)))) (by decide +kernel)

theorem scan_0792 : Covers (claim right rm6 .regular .middle) ((((((rightRect.cutX false).cutX false).cutZ true).cutZ false).cutZ false).cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

end Spencer.Legendre.P15
