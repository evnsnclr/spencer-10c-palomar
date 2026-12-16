module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel009

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l074_0 : check priceData P074 607 23 14 12 .left .left 2 0 = true := by decide +kernel
private theorem l074_1 : check priceData P074 607 23 14 12 .left .left 2 1 = true := by decide +kernel

theorem checkedLeft074 : checked priceData P074 607 23 14 12 .left .left 2 = true := by
  simp only [checked,show List.range 2 = [0, 1] by decide,List.all_cons,List.all_nil,
    l074_0,l074_1,Bool.and_self]

private theorem r074_0 : check priceData P074 607 23 14 12 .right .plain 2 0 = true := by decide +kernel
private theorem r074_1 : check priceData P074 607 23 14 12 .right .plain 2 1 = true := by decide +kernel

theorem checkedRight074 : checked priceData P074 607 23 14 12 .right .plain 2 = true := by
  simp only [checked,show List.range 2 = [0, 1] by decide,List.all_cons,List.all_nil,
    r074_0,r074_1,Bool.and_self]

end Spencer.Empirical.A269956
