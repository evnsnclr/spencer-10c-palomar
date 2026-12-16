module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel031

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l251_0 : check priceData P251 735 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l251_1 : check priceData P251 735 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l251_2 : check priceData P251 735 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft251 : checked priceData P251 735 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l251_0,l251_1,l251_2,Bool.and_self]

private theorem r251_0 : check priceData P251 735 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r251_1 : check priceData P251 735 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r251_2 : check priceData P251 735 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight251 : checked priceData P251 735 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r251_0,r251_1,r251_2,Bool.and_self]

end Spencer.Empirical.A269956
