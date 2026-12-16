module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel005

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l041_0 : check priceData P041 735 23 15 12 .left .left 6 0 = true := by decide +kernel
private theorem l041_1 : check priceData P041 735 23 15 12 .left .left 6 1 = true := by decide +kernel
private theorem l041_2 : check priceData P041 735 23 15 12 .left .left 6 2 = true := by decide +kernel
private theorem l041_3 : check priceData P041 735 23 15 12 .left .left 6 3 = true := by decide +kernel
private theorem l041_4 : check priceData P041 735 23 15 12 .left .left 6 4 = true := by decide +kernel
private theorem l041_5 : check priceData P041 735 23 15 12 .left .left 6 5 = true := by decide +kernel

theorem checkedLeft041 : checked priceData P041 735 23 15 12 .left .left 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    l041_0,l041_1,l041_2,l041_3,l041_4,l041_5,Bool.and_self]

private theorem r041_0 : check priceData P041 735 23 15 12 .right .plain 6 0 = true := by decide +kernel
private theorem r041_1 : check priceData P041 735 23 15 12 .right .plain 6 1 = true := by decide +kernel
private theorem r041_2 : check priceData P041 735 23 15 12 .right .plain 6 2 = true := by decide +kernel
private theorem r041_3 : check priceData P041 735 23 15 12 .right .plain 6 3 = true := by decide +kernel
private theorem r041_4 : check priceData P041 735 23 15 12 .right .plain 6 4 = true := by decide +kernel
private theorem r041_5 : check priceData P041 735 23 15 12 .right .plain 6 5 = true := by decide +kernel

theorem checkedRight041 : checked priceData P041 735 23 15 12 .right .plain 6 = true := by
  simp only [checked,show List.range 6 = [0, 1, 2, 3, 4, 5] by decide,List.all_cons,List.all_nil,
    r041_0,r041_1,r041_2,r041_3,r041_4,r041_5,Bool.and_self]

end Spencer.Empirical.A269956
