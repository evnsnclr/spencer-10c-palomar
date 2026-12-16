module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel016

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l134_0 : check priceData P134 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l134_1 : check priceData P134 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l134_2 : check priceData P134 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft134 : checked priceData P134 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l134_0,l134_1,l134_2,Bool.and_self]

private theorem r134_0 : check priceData P134 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r134_1 : check priceData P134 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r134_2 : check priceData P134 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight134 : checked priceData P134 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r134_0,r134_1,r134_2,Bool.and_self]

end Spencer.Empirical.A269956
