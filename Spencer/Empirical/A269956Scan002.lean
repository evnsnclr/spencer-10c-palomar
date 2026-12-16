module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel000

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l002_0 : check priceData P002 703 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l002_1 : check priceData P002 703 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l002_2 : check priceData P002 703 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft002 : checked priceData P002 703 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l002_0,l002_1,l002_2,Bool.and_self]

private theorem r002_0 : check priceData P002 703 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r002_1 : check priceData P002 703 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r002_2 : check priceData P002 703 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight002 : checked priceData P002 703 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r002_0,r002_1,r002_2,Bool.and_self]

end Spencer.Empirical.A269956
