module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel015

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l120_0 : check priceData P120 607 23 14 12 .left .left 2 0 = true := by decide +kernel
private theorem l120_1 : check priceData P120 607 23 14 12 .left .left 2 1 = true := by decide +kernel

theorem checkedLeft120 : checked priceData P120 607 23 14 12 .left .left 2 = true := by
  simp only [checked,show List.range 2 = [0, 1] by decide,List.all_cons,List.all_nil,
    l120_0,l120_1,Bool.and_self]

private theorem r120_0 : check priceData P120 607 23 14 12 .right .plain 2 0 = true := by decide +kernel
private theorem r120_1 : check priceData P120 607 23 14 12 .right .plain 2 1 = true := by decide +kernel

theorem checkedRight120 : checked priceData P120 607 23 14 12 .right .plain 2 = true := by
  simp only [checked,show List.range 2 = [0, 1] by decide,List.all_cons,List.all_nil,
    r120_0,r120_1,Bool.and_self]

end Spencer.Empirical.A269956
