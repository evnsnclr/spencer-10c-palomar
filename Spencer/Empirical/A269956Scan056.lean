module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel007

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l056_0 : check priceData P056 703 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l056_1 : check priceData P056 703 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l056_2 : check priceData P056 703 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l056_3 : check priceData P056 703 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l056_4 : check priceData P056 703 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l056_5 : check priceData P056 703 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft056 : checked priceData P056 703 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l056_0,l056_1,l056_2,l056_3,l056_4,l056_5,Bool.and_self]

private theorem r056_0 : check priceData P056 703 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r056_1 : check priceData P056 703 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r056_2 : check priceData P056 703 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r056_3 : check priceData P056 703 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r056_4 : check priceData P056 703 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r056_5 : check priceData P056 703 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight056 : checked priceData P056 703 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r056_0,r056_1,r056_2,r056_3,r056_4,r056_5,Bool.and_self]

end Spencer.Empirical.A269956
