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

theorem scan_0664 : Covers (claim left.vals rm9 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX false).cutZ false).cutZ false).cutZ false) := by
  exact checked (.x (.z (.leaf 1) (.x (.leaf 2) (.leaf 1))) (.leaf 1)) (by decide +kernel)

theorem scan_0665 : Covers (claim left.vals rm9 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX false).cutZ false).cutZ false).cutZ true) := by
  exact checked (.x (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0666 : Covers (claim left.vals rm9 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX false).cutZ false).cutZ true) := by
  exact checked (.leaf 2) (by decide +kernel)

theorem scan_0667 : Covers (claim left.vals rm9 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX false).cutZ true) := by
  exact checked (.z (.leaf 2) (.leaf 1)) (by decide +kernel)

theorem scan_0668 : Covers (claim left.vals rm9 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutX false).cutX true) := by
  exact checked (.z (.leaf 1) (.leaf 6)) (by decide +kernel)

theorem scan_0669 : Covers (claim left.vals rm9 .regular .middle) ((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ false) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0670 : Covers (claim left.vals rm9 .regular .middle) (((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX false) := by
  exact checked (.z (.leaf 6) (.leaf 6)) (by decide +kernel)

theorem scan_0671 : Covers (claim left.vals rm9 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX true).cutZ false).cutX false) := by
  exact checked (.z (.leaf 6) (.leaf 6)) (by decide +kernel)

end Spencer.Legendre.P15
