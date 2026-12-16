module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel033

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l267_0 : check priceData P267 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l267_1 : check priceData P267 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l267_2 : check priceData P267 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft267 : checked priceData P267 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l267_0,l267_1,l267_2,Bool.and_self]

private theorem r267_0 : check priceData P267 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r267_1 : check priceData P267 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r267_2 : check priceData P267 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight267 : checked priceData P267 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r267_0,r267_1,r267_2,Bool.and_self]

end Spencer.Empirical.A269956
