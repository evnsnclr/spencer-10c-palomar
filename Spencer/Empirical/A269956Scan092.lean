module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel011

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l092_0 : check priceData P092 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l092_1 : check priceData P092 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l092_2 : check priceData P092 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft092 : checked priceData P092 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l092_0,l092_1,l092_2,Bool.and_self]

private theorem r092_0 : check priceData P092 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r092_1 : check priceData P092 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r092_2 : check priceData P092 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight092 : checked priceData P092 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r092_0,r092_1,r092_2,Bool.and_self]

end Spencer.Empirical.A269956
