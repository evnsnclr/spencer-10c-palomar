module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel018

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l145_0 : check priceData P145 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l145_1 : check priceData P145 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l145_2 : check priceData P145 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l145_3 : check priceData P145 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l145_4 : check priceData P145 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft145 : checked priceData P145 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l145_0,l145_1,l145_2,l145_3,l145_4,Bool.and_self]

private theorem r145_0 : check priceData P145 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r145_1 : check priceData P145 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r145_2 : check priceData P145 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r145_3 : check priceData P145 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r145_4 : check priceData P145 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight145 : checked priceData P145 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r145_0,r145_1,r145_2,r145_3,r145_4,Bool.and_self]

end Spencer.Empirical.A269956
