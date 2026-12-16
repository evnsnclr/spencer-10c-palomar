module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel032

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l256_0 : check priceData P256 671 23 14 12 .left .left 2 0 = true := by decide +kernel
private theorem l256_1 : check priceData P256 671 23 14 12 .left .left 2 1 = true := by decide +kernel

theorem checkedLeft256 : checked priceData P256 671 23 14 12 .left .left 2 = true := by
  simp only [checked,show List.range 2 = [0, 1] by decide,List.all_cons,List.all_nil,
    l256_0,l256_1,Bool.and_self]

private theorem r256_0 : check priceData P256 671 23 14 12 .right .plain 2 0 = true := by decide +kernel
private theorem r256_1 : check priceData P256 671 23 14 12 .right .plain 2 1 = true := by decide +kernel

theorem checkedRight256 : checked priceData P256 671 23 14 12 .right .plain 2 = true := by
  simp only [checked,show List.range 2 = [0, 1] by decide,List.all_cons,List.all_nil,
    r256_0,r256_1,Bool.and_self]

end Spencer.Empirical.A269956
