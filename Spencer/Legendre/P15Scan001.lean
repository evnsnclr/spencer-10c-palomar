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

theorem scan_0009 : Covers (claim tail rm6 .tail .middle) ((unitRect.cutZ false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0010 : Covers (claim tail rm6 .tail .middle) (unitRect.cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0011 : Covers (claim tail rm7 .tail .middle) unitRect := by
  exact checked (.z (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0012 : Covers (claim tail rm8 .tail .middle) (unitRect.cutZ false) := by
  exact checked (.z (.z (.leaf 2) (.z (.leaf 2) (.leaf 0))) (.leaf 0)) (by decide +kernel)

theorem scan_0013 : Covers (claim tail rm8 .tail .middle) (unitRect.cutZ true) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0014 : Covers (claim tail rm9 .tail .middle) unitRect := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0015 : Covers (leftShape) leftRect := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0016 : Covers (claim fixed.vals rlow .fixed .low) unitRect := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0017 : Covers (claim fixed.vals rhigh .fixed .high) unitRect := by
  exact checked (.leaf 0) (by decide +kernel)

end Spencer.Legendre.P15
