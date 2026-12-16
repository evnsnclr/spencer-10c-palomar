module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel006

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l055_0 : check priceData P055 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l055_1 : check priceData P055 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l055_2 : check priceData P055 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l055_3 : check priceData P055 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l055_4 : check priceData P055 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft055 : checked priceData P055 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l055_0,l055_1,l055_2,l055_3,l055_4,Bool.and_self]

private theorem r055_0 : check priceData P055 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r055_1 : check priceData P055 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r055_2 : check priceData P055 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r055_3 : check priceData P055 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r055_4 : check priceData P055 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight055 : checked priceData P055 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r055_0,r055_1,r055_2,r055_3,r055_4,Bool.and_self]

end Spencer.Empirical.A269956
