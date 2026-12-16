module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel014

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l116_0 : check priceData P116 703 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l116_1 : check priceData P116 703 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l116_2 : check priceData P116 703 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l116_3 : check priceData P116 703 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l116_4 : check priceData P116 703 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l116_5 : check priceData P116 703 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l116_6 : check priceData P116 703 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft116 : checked priceData P116 703 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l116_0,l116_1,l116_2,l116_3,l116_4,l116_5,l116_6,Bool.and_self]

private theorem r116_0 : check priceData P116 703 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r116_1 : check priceData P116 703 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r116_2 : check priceData P116 703 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r116_3 : check priceData P116 703 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r116_4 : check priceData P116 703 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r116_5 : check priceData P116 703 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r116_6 : check priceData P116 703 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight116 : checked priceData P116 703 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r116_0,r116_1,r116_2,r116_3,r116_4,r116_5,r116_6,Bool.and_self]

end Spencer.Empirical.A269956
