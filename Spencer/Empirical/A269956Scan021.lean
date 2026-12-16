module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel002

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l021_0 : check priceData P021 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l021_1 : check priceData P021 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l021_2 : check priceData P021 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l021_3 : check priceData P021 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l021_4 : check priceData P021 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft021 : checked priceData P021 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l021_0,l021_1,l021_2,l021_3,l021_4,Bool.and_self]

private theorem r021_0 : check priceData P021 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r021_1 : check priceData P021 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r021_2 : check priceData P021 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r021_3 : check priceData P021 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r021_4 : check priceData P021 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight021 : checked priceData P021 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r021_0,r021_1,r021_2,r021_3,r021_4,Bool.and_self]

end Spencer.Empirical.A269956
