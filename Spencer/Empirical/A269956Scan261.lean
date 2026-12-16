module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel032

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l261_0 : check priceData P261 735 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l261_1 : check priceData P261 735 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l261_2 : check priceData P261 735 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft261 : checked priceData P261 735 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l261_0,l261_1,l261_2,Bool.and_self]

private theorem r261_0 : check priceData P261 735 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r261_1 : check priceData P261 735 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r261_2 : check priceData P261 735 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight261 : checked priceData P261 735 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r261_0,r261_1,r261_2,Bool.and_self]

end Spencer.Empirical.A269956
