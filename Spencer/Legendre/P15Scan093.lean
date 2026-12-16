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

theorem scan_0672 : Covers (claim left.vals rm9 .regular .middle) (((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX true).cutZ false).cutX true) := by
  exact checked (.x (.z (.leaf 6) (.leaf 6)) (.leaf 6)) (by decide +kernel)

theorem scan_0673 : Covers (claim left.vals rm9 .regular .middle) ((((((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX false).cutZ true).cutX true).cutZ true) := by
  exact checked (.leaf 6) (by decide +kernel)

theorem scan_0674 : Covers (claim left.vals rm9 .regular .middle) (((((leftRect.cutX false).cutX true).cutX false).cutX true).cutX true) := by
  exact checked (.z (.leaf 3) (.leaf 3)) (by decide +kernel)

theorem scan_0675 : Covers (claim left.vals rm9 .regular .middle) (((leftRect.cutX false).cutX true).cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0676 : Covers (claim left.vals rm9 .regular .middle) (leftRect.cutX true) := by
  exact checked (.leaf 3) (by decide +kernel)

theorem scan_0677 : Covers (rightShape) rightRect := by
  exact checked (.x (.leaf 0) (.leaf 0)) (by decide +kernel)

theorem scan_0678 : Covers (claim right rlow .regular .low) (((((rightRect.cutX false).cutX false).cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0679 : Covers (claim right rlow .regular .low) ((((((rightRect.cutX false).cutX false).cutX false).cutX false).cutZ true).cutZ false) := by
  exact checked (.x (.leaf 1) (.z (.z (.leaf 1) (.leaf 1)) (.leaf 1))) (by decide +kernel)

theorem scan_0680 : Covers (claim right rlow .regular .low) ((((((rightRect.cutX false).cutX false).cutX false).cutX false).cutZ true).cutZ true) := by
  exact checked (.leaf 1) (by decide +kernel)

end Spencer.Legendre.P15
