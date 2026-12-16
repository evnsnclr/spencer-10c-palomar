module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel029

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l235_0 : check priceData P235 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l235_1 : check priceData P235 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l235_2 : check priceData P235 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft235 : checked priceData P235 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l235_0,l235_1,l235_2,Bool.and_self]

private theorem r235_0 : check priceData P235 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r235_1 : check priceData P235 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r235_2 : check priceData P235 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight235 : checked priceData P235 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r235_0,r235_1,r235_2,Bool.and_self]

end Spencer.Empirical.A269956
