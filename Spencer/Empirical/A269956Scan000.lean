module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel000

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l000_0 : check priceData P000 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l000_1 : check priceData P000 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l000_2 : check priceData P000 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft000 : checked priceData P000 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l000_0,l000_1,l000_2,Bool.and_self]

private theorem r000_0 : check priceData P000 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r000_1 : check priceData P000 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r000_2 : check priceData P000 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight000 : checked priceData P000 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r000_0,r000_1,r000_2,Bool.and_self]

end Spencer.Empirical.A269956
