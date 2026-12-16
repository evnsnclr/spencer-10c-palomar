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

theorem scan_0681 : Covers (claim right rlow .regular .low) (((((rightRect.cutX false).cutX false).cutX false).cutX true).cutZ false) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0682 : Covers (claim right rlow .regular .low) (((((rightRect.cutX false).cutX false).cutX false).cutX true).cutZ true) := by
  exact checked (.z (.z (.z (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)) (by decide +kernel)

theorem scan_0683 : Covers (claim right rlow .regular .low) (((rightRect.cutX false).cutX false).cutX true) := by
  exact checked (.z (.leaf 1) (.leaf 1)) (by decide +kernel)

theorem scan_0684 : Covers (claim right rlow .regular .low) ((rightRect.cutX false).cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0685 : Covers (claim right rlow .regular .low) (rightRect.cutX true) := by
  exact checked (.leaf 1) (by decide +kernel)

theorem scan_0686 : Covers (claim right rhigh .regular .high) rightRect := by
  exact checked (.x (.leaf 1) (.x (.leaf 1) (.x (.leaf 1) (.leaf 1)))) (by decide +kernel)

theorem scan_0687 : Covers (claim right rm0 .regular .middle) (((((rightRect.cutX false).cutX false).cutX false).cutX false).cutZ false) := by
  exact checked (.leaf 6) (by decide +kernel)

end Spencer.Legendre.P15
