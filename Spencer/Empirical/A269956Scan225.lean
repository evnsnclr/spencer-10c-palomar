module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel028

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l225_0 : check priceData P225 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l225_1 : check priceData P225 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l225_2 : check priceData P225 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft225 : checked priceData P225 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l225_0,l225_1,l225_2,Bool.and_self]

private theorem r225_0 : check priceData P225 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r225_1 : check priceData P225 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r225_2 : check priceData P225 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight225 : checked priceData P225 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r225_0,r225_1,r225_2,Bool.and_self]

end Spencer.Empirical.A269956
