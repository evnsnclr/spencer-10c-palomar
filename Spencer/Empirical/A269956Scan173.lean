module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel021

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l173_0 : check priceData P173 607 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l173_1 : check priceData P173 607 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l173_2 : check priceData P173 607 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft173 : checked priceData P173 607 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l173_0,l173_1,l173_2,Bool.and_self]

private theorem r173_0 : check priceData P173 607 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r173_1 : check priceData P173 607 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r173_2 : check priceData P173 607 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight173 : checked priceData P173 607 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r173_0,r173_1,r173_2,Bool.and_self]

end Spencer.Empirical.A269956
