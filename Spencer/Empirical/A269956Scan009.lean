module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel001

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l009_0 : check priceData P009 735 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l009_1 : check priceData P009 735 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l009_2 : check priceData P009 735 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft009 : checked priceData P009 735 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l009_0,l009_1,l009_2,Bool.and_self]

private theorem r009_0 : check priceData P009 735 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r009_1 : check priceData P009 735 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r009_2 : check priceData P009 735 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight009 : checked priceData P009 735 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r009_0,r009_1,r009_2,Bool.and_self]

end Spencer.Empirical.A269956
