module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel033

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l264_0 : check priceData P264 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l264_1 : check priceData P264 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l264_2 : check priceData P264 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft264 : checked priceData P264 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l264_0,l264_1,l264_2,Bool.and_self]

private theorem r264_0 : check priceData P264 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r264_1 : check priceData P264 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r264_2 : check priceData P264 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight264 : checked priceData P264 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r264_0,r264_1,r264_2,Bool.and_self]

end Spencer.Empirical.A269956
