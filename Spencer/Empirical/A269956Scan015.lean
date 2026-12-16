module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel001

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l015_0 : check priceData P015 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l015_1 : check priceData P015 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l015_2 : check priceData P015 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft015 : checked priceData P015 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l015_0,l015_1,l015_2,Bool.and_self]

private theorem r015_0 : check priceData P015 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r015_1 : check priceData P015 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r015_2 : check priceData P015 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight015 : checked priceData P015 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r015_0,r015_1,r015_2,Bool.and_self]

end Spencer.Empirical.A269956
