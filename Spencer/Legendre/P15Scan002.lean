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

theorem scan_0018 : Covers (claim fixed.vals rm0 .fixed .middle) (unitRect.cutZ false) := by
  exact checked (.z (.z (.leaf 0) (.z (.leaf 0) (.leaf 2))) (.leaf 1)) (by decide +kernel)

theorem scan_0019 : Covers (claim fixed.vals rm0 .fixed .middle) (unitRect.cutZ true) := by
  exact checked (.z (.z (.z (.leaf 2) (.leaf 0)) (.leaf 0)) (.leaf 0)) (by decide +kernel)

theorem scan_0020 : Covers (claim fixed.vals rm1 .fixed .middle) unitRect := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0021 : Covers (claim fixed.vals rm2 .fixed .middle) unitRect := by
  exact checked (.z (.z (.z (.leaf 1) (.leaf 2)) (.leaf 0)) (.leaf 0)) (by decide +kernel)

theorem scan_0022 : Covers (claim fixed.vals rm3 .fixed .middle) unitRect := by
  exact checked (.z (.z (.leaf 2) (.leaf 0)) (.leaf 0)) (by decide +kernel)

end Spencer.Legendre.P15
