module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel003

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l030_0 : check priceData P030 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l030_1 : check priceData P030 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l030_2 : check priceData P030 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft030 : checked priceData P030 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l030_0,l030_1,l030_2,Bool.and_self]

private theorem r030_0 : check priceData P030 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r030_1 : check priceData P030 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r030_2 : check priceData P030 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight030 : checked priceData P030 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r030_0,r030_1,r030_2,Bool.and_self]

end Spencer.Empirical.A269956
