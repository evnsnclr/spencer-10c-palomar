module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel007

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l060_0 : check priceData P060 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l060_1 : check priceData P060 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l060_2 : check priceData P060 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft060 : checked priceData P060 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l060_0,l060_1,l060_2,Bool.and_self]

private theorem r060_0 : check priceData P060 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r060_1 : check priceData P060 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r060_2 : check priceData P060 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight060 : checked priceData P060 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r060_0,r060_1,r060_2,Bool.and_self]

end Spencer.Empirical.A269956
