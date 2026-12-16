module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel028

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l229_0 : check priceData P229 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l229_1 : check priceData P229 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l229_2 : check priceData P229 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft229 : checked priceData P229 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l229_0,l229_1,l229_2,Bool.and_self]

private theorem r229_0 : check priceData P229 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r229_1 : check priceData P229 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r229_2 : check priceData P229 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight229 : checked priceData P229 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r229_0,r229_1,r229_2,Bool.and_self]

end Spencer.Empirical.A269956
