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

theorem scan_0688 : Covers (claim right rm0 .regular .middle) ((((((rightRect.cutX false).cutX false).cutX false).cutX false).cutZ true).cutZ false) := by
  exact checked (.z (.x (.z (.leaf 6) (.leaf 6)) (.leaf 3)) (.leaf 6)) (by decide +kernel)

theorem scan_0689 : Covers (claim right rm0 .regular .middle) ((((((rightRect.cutX false).cutX false).cutX false).cutX false).cutZ true).cutZ true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0690 : Covers (claim right rm0 .regular .middle) ((((rightRect.cutX false).cutX false).cutX false).cutX true) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0691 : Covers (claim right rm0 .regular .middle) (((rightRect.cutX false).cutX false).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0692 : Covers (claim right rm0 .regular .middle) ((rightRect.cutX false).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0693 : Covers (claim right rm0 .regular .middle) (rightRect.cutX true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0694 : Covers (claim right rm1 .regular .middle) (((rightRect.cutX false).cutX false).cutZ false) := by
  exact checked (.x (.x (.leaf 3) (.leaf 5)) (.leaf 5)) (by decide +kernel)

end Spencer.Legendre.P15
