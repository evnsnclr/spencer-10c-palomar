module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel032

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l259_0 : check priceData P259 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l259_1 : check priceData P259 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l259_2 : check priceData P259 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft259 : checked priceData P259 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l259_0,l259_1,l259_2,Bool.and_self]

private theorem r259_0 : check priceData P259 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r259_1 : check priceData P259 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r259_2 : check priceData P259 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight259 : checked priceData P259 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r259_0,r259_1,r259_2,Bool.and_self]

end Spencer.Empirical.A269956
