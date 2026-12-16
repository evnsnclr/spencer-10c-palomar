module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel029

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l236_0 : check priceData P236 607 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l236_1 : check priceData P236 607 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l236_2 : check priceData P236 607 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft236 : checked priceData P236 607 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l236_0,l236_1,l236_2,Bool.and_self]

private theorem r236_0 : check priceData P236 607 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r236_1 : check priceData P236 607 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r236_2 : check priceData P236 607 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight236 : checked priceData P236 607 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r236_0,r236_1,r236_2,Bool.and_self]

end Spencer.Empirical.A269956
