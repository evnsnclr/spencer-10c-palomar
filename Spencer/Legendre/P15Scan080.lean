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

theorem scan_0580 : Covers (claim left.vals rm5 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutX false).cutX false).cutZ false) := by
  exact checked (.x (.leaf 6) (.z (.leaf 6) (.x (.leaf 6) (.leaf 5)))) (by decide +kernel)

theorem scan_0581 : Covers (claim left.vals rm5 .regular .middle) (((((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutX false).cutX false).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0582 : Covers (claim left.vals rm5 .regular .middle) ((((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutX false).cutX true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0583 : Covers (claim left.vals rm5 .regular .middle) (((((leftRect.cutX true).cutX false).cutZ true).cutZ false).cutX true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0584 : Covers (claim left.vals rm5 .regular .middle) ((((leftRect.cutX true).cutX false).cutZ true).cutZ true) := by
  exact checked (.leaf 5) (by decide +kernel)

theorem scan_0585 : Covers (claim left.vals rm5 .regular .middle) ((leftRect.cutX true).cutX true) := by
  exact checked (.z (.leaf 3) (.z (.leaf 3) (.leaf 3))) (by decide +kernel)

theorem scan_0586 : Covers (claim left.vals rm6 .regular .middle) ((((((leftRect.cutX false).cutX false).cutX false).cutZ false).cutZ false).cutZ false) := by
  exact checked (.z (.leaf 1) (.x (.leaf 2) (.z (.leaf 1) (.leaf 2)))) (by decide +kernel)

theorem scan_0587 : Covers (claim left.vals rm6 .regular .middle) ((((((leftRect.cutX false).cutX false).cutX false).cutZ false).cutZ false).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

end Spencer.Legendre.P15
