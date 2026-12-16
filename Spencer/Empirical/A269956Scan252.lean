module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel031

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l252_0 : check priceData P252 735 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l252_1 : check priceData P252 735 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l252_2 : check priceData P252 735 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft252 : checked priceData P252 735 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l252_0,l252_1,l252_2,Bool.and_self]

private theorem r252_0 : check priceData P252 735 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r252_1 : check priceData P252 735 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r252_2 : check priceData P252 735 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight252 : checked priceData P252 735 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r252_0,r252_1,r252_2,Bool.and_self]

end Spencer.Empirical.A269956
