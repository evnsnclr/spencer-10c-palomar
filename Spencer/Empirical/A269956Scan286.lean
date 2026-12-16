module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel035

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l286_0 : check priceData P286 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l286_1 : check priceData P286 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l286_2 : check priceData P286 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l286_3 : check priceData P286 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft286 : checked priceData P286 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l286_0,l286_1,l286_2,l286_3,Bool.and_self]

private theorem r286_0 : check priceData P286 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r286_1 : check priceData P286 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r286_2 : check priceData P286 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r286_3 : check priceData P286 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight286 : checked priceData P286 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r286_0,r286_1,r286_2,r286_3,Bool.and_self]

end Spencer.Empirical.A269956
