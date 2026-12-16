module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel037

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l300_0 : check priceData P300 703 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l300_1 : check priceData P300 703 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l300_2 : check priceData P300 703 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l300_3 : check priceData P300 703 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft300 : checked priceData P300 703 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l300_0,l300_1,l300_2,l300_3,Bool.and_self]

private theorem r300_0 : check priceData P300 703 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r300_1 : check priceData P300 703 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r300_2 : check priceData P300 703 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r300_3 : check priceData P300 703 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight300 : checked priceData P300 703 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r300_0,r300_1,r300_2,r300_3,Bool.and_self]

end Spencer.Empirical.A269956
