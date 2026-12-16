module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel006

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l050_0 : check priceData P050 703 23 16 12 .left .left 9 0 = true := by decide +kernel
private theorem l050_1 : check priceData P050 703 23 16 12 .left .left 9 1 = true := by decide +kernel
private theorem l050_2 : check priceData P050 703 23 16 12 .left .left 9 2 = true := by decide +kernel
private theorem l050_3 : check priceData P050 703 23 16 12 .left .left 9 3 = true := by decide +kernel
private theorem l050_4 : check priceData P050 703 23 16 12 .left .left 9 4 = true := by decide +kernel
private theorem l050_5 : check priceData P050 703 23 16 12 .left .left 9 5 = true := by decide +kernel
private theorem l050_6 : check priceData P050 703 23 16 12 .left .left 9 6 = true := by decide +kernel
private theorem l050_7 : check priceData P050 703 23 16 12 .left .left 9 7 = true := by decide +kernel
private theorem l050_8 : check priceData P050 703 23 16 12 .left .left 9 8 = true := by decide +kernel

theorem checkedLeft050 : checked priceData P050 703 23 16 12 .left .left 9 = true := by
  simp only [checked,show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide,List.all_cons,List.all_nil,
    l050_0,l050_1,l050_2,l050_3,l050_4,l050_5,l050_6,l050_7,l050_8,Bool.and_self]

private theorem r050_0 : check priceData P050 703 23 16 12 .right .plain 9 0 = true := by decide +kernel
private theorem r050_1 : check priceData P050 703 23 16 12 .right .plain 9 1 = true := by decide +kernel
private theorem r050_2 : check priceData P050 703 23 16 12 .right .plain 9 2 = true := by decide +kernel
private theorem r050_3 : check priceData P050 703 23 16 12 .right .plain 9 3 = true := by decide +kernel
private theorem r050_4 : check priceData P050 703 23 16 12 .right .plain 9 4 = true := by decide +kernel
private theorem r050_5 : check priceData P050 703 23 16 12 .right .plain 9 5 = true := by decide +kernel
private theorem r050_6 : check priceData P050 703 23 16 12 .right .plain 9 6 = true := by decide +kernel
private theorem r050_7 : check priceData P050 703 23 16 12 .right .plain 9 7 = true := by decide +kernel
private theorem r050_8 : check priceData P050 703 23 16 12 .right .plain 9 8 = true := by decide +kernel

theorem checkedRight050 : checked priceData P050 703 23 16 12 .right .plain 9 = true := by
  simp only [checked,show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide,List.all_cons,List.all_nil,
    r050_0,r050_1,r050_2,r050_3,r050_4,r050_5,r050_6,r050_7,r050_8,Bool.and_self]

end Spencer.Empirical.A269956
