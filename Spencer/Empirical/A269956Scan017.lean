module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel002

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l017_0 : check priceData P017 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l017_1 : check priceData P017 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l017_2 : check priceData P017 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft017 : checked priceData P017 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l017_0,l017_1,l017_2,Bool.and_self]

private theorem r017_0 : check priceData P017 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r017_1 : check priceData P017 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r017_2 : check priceData P017 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight017 : checked priceData P017 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r017_0,r017_1,r017_2,Bool.and_self]

end Spencer.Empirical.A269956
