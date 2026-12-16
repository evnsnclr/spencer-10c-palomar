module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel024

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l197_0 : check priceData P197 671 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l197_1 : check priceData P197 671 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l197_2 : check priceData P197 671 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft197 : checked priceData P197 671 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l197_0,l197_1,l197_2,Bool.and_self]

private theorem r197_0 : check priceData P197 671 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r197_1 : check priceData P197 671 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r197_2 : check priceData P197 671 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight197 : checked priceData P197 671 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r197_0,r197_1,r197_2,Bool.and_self]

end Spencer.Empirical.A269956
