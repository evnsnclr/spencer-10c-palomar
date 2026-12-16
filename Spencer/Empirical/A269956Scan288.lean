module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel036

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l288_0 : check priceData P288 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l288_1 : check priceData P288 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l288_2 : check priceData P288 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l288_3 : check priceData P288 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft288 : checked priceData P288 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l288_0,l288_1,l288_2,l288_3,Bool.and_self]

private theorem r288_0 : check priceData P288 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r288_1 : check priceData P288 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r288_2 : check priceData P288 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r288_3 : check priceData P288 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight288 : checked priceData P288 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r288_0,r288_1,r288_2,r288_3,Bool.and_self]

end Spencer.Empirical.A269956
