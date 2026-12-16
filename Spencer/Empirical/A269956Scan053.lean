module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel006

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l053_0 : check priceData P053 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l053_1 : check priceData P053 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l053_2 : check priceData P053 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l053_3 : check priceData P053 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l053_4 : check priceData P053 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft053 : checked priceData P053 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l053_0,l053_1,l053_2,l053_3,l053_4,Bool.and_self]

private theorem r053_0 : check priceData P053 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r053_1 : check priceData P053 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r053_2 : check priceData P053 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r053_3 : check priceData P053 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r053_4 : check priceData P053 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight053 : checked priceData P053 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r053_0,r053_1,r053_2,r053_3,r053_4,Bool.and_self]

end Spencer.Empirical.A269956
