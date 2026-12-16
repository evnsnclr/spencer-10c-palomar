module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel035

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l287_0 : check priceData P287 703 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l287_1 : check priceData P287 703 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l287_2 : check priceData P287 703 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l287_3 : check priceData P287 703 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft287 : checked priceData P287 703 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l287_0,l287_1,l287_2,l287_3,Bool.and_self]

private theorem r287_0 : check priceData P287 703 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r287_1 : check priceData P287 703 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r287_2 : check priceData P287 703 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r287_3 : check priceData P287 703 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight287 : checked priceData P287 703 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r287_0,r287_1,r287_2,r287_3,Bool.and_self]

end Spencer.Empirical.A269956
