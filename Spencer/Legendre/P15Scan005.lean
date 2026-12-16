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

theorem scan_0035 : Covers (rank left.vals.W left.R left.H rm0 .middle) (leftRect.cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0036 : Covers (rank left.vals.W left.R left.H rm0 .middle) ((leftRect.cutX true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0037 : Covers (rank left.vals.W left.R left.H rm0 .middle) (((leftRect.cutX true).cutX true).cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0038 : Covers (rank left.vals.W left.R left.H rm0 .middle) (((((leftRect.cutX true).cutX true).cutX true).cutX false).cutZ false) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0039 : Covers (rank left.vals.W left.R left.H rm0 .middle) (((((leftRect.cutX true).cutX true).cutX true).cutX false).cutZ true) := by
  exact checked (.x (.z (.leaf 0) (.x (.leaf 0) (.leaf 2))) (.leaf 2)) (by decide +kernel)

theorem scan_0040 : Covers (rank left.vals.W left.R left.H rm0 .middle) ((((leftRect.cutX true).cutX true).cutX true).cutX true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0041 : Covers (rank left.vals.W left.R left.H rm1 .middle) (leftRect.cutX false) := by
  exact checked (.leaf 0) (by decide +kernel)

theorem scan_0042 : Covers (rank left.vals.W left.R left.H rm1 .middle) ((leftRect.cutX true).cutX false) := by
  exact checked (.x (.leaf 0) (.x (.leaf 0) (.z (.leaf 0) (.leaf 2)))) (by decide +kernel)

theorem scan_0043 : Covers (rank left.vals.W left.R left.H rm1 .middle) (((leftRect.cutX true).cutX true).cutX false) := by
  exact checked (.leaf 2) (by decide +kernel)

end Spencer.Legendre.P15
