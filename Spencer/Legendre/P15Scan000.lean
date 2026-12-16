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

theorem scan_0000 : Covers (claim tail rlow .tail .low) unitRect := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0001 : Covers (claim tail rhigh .tail .high) unitRect := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0002 : Covers (claim tail rm0 .tail .middle) unitRect := by
  exact checked (.z (.leaf 0) (.leaf 0)) (by decide +kernel)

theorem scan_0003 : Covers (claim tail rm1 .tail .middle) unitRect := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0004 : Covers (claim tail rm2 .tail .middle) unitRect := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0005 : Covers (claim tail rm3 .tail .middle) unitRect := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0006 : Covers (claim tail rm4 .tail .middle) unitRect := by
  exact checked (.z (.leaf 1) (.z (.leaf 1) (.z (.leaf 2) (.leaf 0)))) (by decide +kernel)

theorem scan_0007 : Covers (claim tail rm5 .tail .middle) unitRect := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0008 : Covers (claim tail rm6 .tail .middle) ((unitRect.cutZ false).cutZ false) := by
  exact checked (.z (.z (.leaf 0) (.z (.leaf 0) (.leaf 2))) (.leaf 1)) (by decide +kernel)

end Spencer.Legendre.P15
