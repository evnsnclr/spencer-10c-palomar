module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel002

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l020_0 : check priceData P020 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l020_1 : check priceData P020 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l020_2 : check priceData P020 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l020_3 : check priceData P020 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l020_4 : check priceData P020 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft020 : checked priceData P020 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l020_0,l020_1,l020_2,l020_3,l020_4,Bool.and_self]

private theorem r020_0 : check priceData P020 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r020_1 : check priceData P020 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r020_2 : check priceData P020 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r020_3 : check priceData P020 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r020_4 : check priceData P020 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight020 : checked priceData P020 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r020_0,r020_1,r020_2,r020_3,r020_4,Bool.and_self]

end Spencer.Empirical.A269956
