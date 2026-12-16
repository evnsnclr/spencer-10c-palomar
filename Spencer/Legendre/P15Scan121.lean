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

theorem scan_0848 : Covers (claim right rm7 .regular .middle) (((((rightRect.cutX true).cutX true).cutZ true).cutZ true).cutX true) := by
  exact checked (.x (.leaf 4) (.x (.leaf 4) (.leaf 4))) (by decide +kernel)

theorem scan_0849 : Covers (claim right rm8 .regular .middle) (rightRect.cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0850 : Covers (claim right rm8 .regular .middle) ((rightRect.cutX true).cutX false) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0851 : Covers (claim right rm8 .regular .middle) (((rightRect.cutX true).cutX true).cutX false) := by
  exact checked (.z (.z (.z (.leaf 5) (.leaf 3)) (.leaf 3)) (.leaf 3)) (by decide +kernel)

theorem scan_0852 : Covers (claim right rm8 .regular .middle) ((((rightRect.cutX true).cutX true).cutX true).cutX false) := by
  exact checked (.z (.z (.z (.leaf 5) (.leaf 3)) (.leaf 3)) (.leaf 3)) (by decide +kernel)

end Spencer.Legendre.P15
