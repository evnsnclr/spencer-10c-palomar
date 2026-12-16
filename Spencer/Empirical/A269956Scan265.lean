module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel033

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l265_0 : check priceData P265 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l265_1 : check priceData P265 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l265_2 : check priceData P265 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft265 : checked priceData P265 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l265_0,l265_1,l265_2,Bool.and_self]

private theorem r265_0 : check priceData P265 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r265_1 : check priceData P265 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r265_2 : check priceData P265 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight265 : checked priceData P265 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r265_0,r265_1,r265_2,Bool.and_self]

end Spencer.Empirical.A269956
