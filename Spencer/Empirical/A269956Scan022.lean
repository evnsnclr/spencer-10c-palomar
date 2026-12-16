module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel002

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l022_0 : check priceData P022 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l022_1 : check priceData P022 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l022_2 : check priceData P022 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l022_3 : check priceData P022 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l022_4 : check priceData P022 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft022 : checked priceData P022 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l022_0,l022_1,l022_2,l022_3,l022_4,Bool.and_self]

private theorem r022_0 : check priceData P022 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r022_1 : check priceData P022 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r022_2 : check priceData P022 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r022_3 : check priceData P022 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r022_4 : check priceData P022 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight022 : checked priceData P022 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r022_0,r022_1,r022_2,r022_3,r022_4,Bool.and_self]

end Spencer.Empirical.A269956
