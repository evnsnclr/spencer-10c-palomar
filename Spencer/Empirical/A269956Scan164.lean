module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel020

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l164_0 : check priceData P164 607 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l164_1 : check priceData P164 607 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l164_2 : check priceData P164 607 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft164 : checked priceData P164 607 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l164_0,l164_1,l164_2,Bool.and_self]

private theorem r164_0 : check priceData P164 607 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r164_1 : check priceData P164 607 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r164_2 : check priceData P164 607 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight164 : checked priceData P164 607 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r164_0,r164_1,r164_2,Bool.and_self]

end Spencer.Empirical.A269956
