module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel024

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l198_0 : check priceData P198 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l198_1 : check priceData P198 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l198_2 : check priceData P198 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft198 : checked priceData P198 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l198_0,l198_1,l198_2,Bool.and_self]

private theorem r198_0 : check priceData P198 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r198_1 : check priceData P198 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r198_2 : check priceData P198 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight198 : checked priceData P198 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r198_0,r198_1,r198_2,Bool.and_self]

end Spencer.Empirical.A269956
