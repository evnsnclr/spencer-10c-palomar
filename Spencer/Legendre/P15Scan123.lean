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

theorem scan_0859 : Covers (claim right rm9 .regular .middle) ((rightRect.cutX true).cutX true) := by
  exact checked (.x (.leaf 3) (.x (.leaf 3) (.x (.leaf 3) (.leaf 3)))) (by decide +kernel)

end Spencer.Legendre.P15
