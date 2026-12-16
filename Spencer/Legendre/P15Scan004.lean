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

theorem scan_0029 : Covers (claim fixed.vals rm7 .fixed .middle) unitRect := by
  exact checked (.z (.leaf 0) (.z (.z (.leaf 2) (.leaf 1)) (.leaf 1))) (by decide +kernel)

theorem scan_0030 : Covers (claim fixed.vals rm8 .fixed .middle) (unitRect.cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0031 : Covers (claim fixed.vals rm8 .fixed .middle) (unitRect.cutZ true) := by
  exact checked (.z (.leaf 0) (.z (.z (.leaf 2) (.leaf 1)) (.leaf 1))) (by decide +kernel)

theorem scan_0032 : Covers (claim fixed.vals rm9 .fixed .middle) (unitRect.cutZ false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0033 : Covers (claim fixed.vals rm9 .fixed .middle) (unitRect.cutZ true) := by
  exact checked (.z (.z (.z (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0034 : Covers (rank left.vals.W left.R left.H rlow .low) leftRect := by
  exact checked (.x (.leaf 0) (.leaf 0)) (by decide +kernel)

end Spencer.Legendre.P15
