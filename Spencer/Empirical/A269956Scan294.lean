module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel036

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l294_0 : check priceData P294 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l294_1 : check priceData P294 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l294_2 : check priceData P294 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l294_3 : check priceData P294 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft294 : checked priceData P294 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l294_0,l294_1,l294_2,l294_3,Bool.and_self]

private theorem r294_0 : check priceData P294 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r294_1 : check priceData P294 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r294_2 : check priceData P294 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r294_3 : check priceData P294 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight294 : checked priceData P294 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r294_0,r294_1,r294_2,r294_3,Bool.and_self]

end Spencer.Empirical.A269956
