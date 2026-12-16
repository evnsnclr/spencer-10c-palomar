module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel024

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l194_0 : check priceData P194 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l194_1 : check priceData P194 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l194_2 : check priceData P194 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft194 : checked priceData P194 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l194_0,l194_1,l194_2,Bool.and_self]

private theorem r194_0 : check priceData P194 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r194_1 : check priceData P194 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r194_2 : check priceData P194 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight194 : checked priceData P194 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r194_0,r194_1,r194_2,Bool.and_self]

end Spencer.Empirical.A269956
