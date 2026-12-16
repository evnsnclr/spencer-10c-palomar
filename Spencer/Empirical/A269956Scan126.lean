module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel015

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l126_0 : check priceData P126 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l126_1 : check priceData P126 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l126_2 : check priceData P126 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l126_3 : check priceData P126 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l126_4 : check priceData P126 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft126 : checked priceData P126 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l126_0,l126_1,l126_2,l126_3,l126_4,Bool.and_self]

private theorem r126_0 : check priceData P126 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r126_1 : check priceData P126 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r126_2 : check priceData P126 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r126_3 : check priceData P126 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r126_4 : check priceData P126 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight126 : checked priceData P126 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r126_0,r126_1,r126_2,r126_3,r126_4,Bool.and_self]

end Spencer.Empirical.A269956
