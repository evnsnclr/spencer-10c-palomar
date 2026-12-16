module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel036

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l295_0 : check priceData P295 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l295_1 : check priceData P295 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l295_2 : check priceData P295 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l295_3 : check priceData P295 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft295 : checked priceData P295 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l295_0,l295_1,l295_2,l295_3,Bool.and_self]

private theorem r295_0 : check priceData P295 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r295_1 : check priceData P295 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r295_2 : check priceData P295 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r295_3 : check priceData P295 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight295 : checked priceData P295 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r295_0,r295_1,r295_2,r295_3,Bool.and_self]

end Spencer.Empirical.A269956
