module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel032

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l260_0 : check priceData P260 639 23 15 12 .left .left 3 0 = true := by decide +kernel
private theorem l260_1 : check priceData P260 639 23 15 12 .left .left 3 1 = true := by decide +kernel
private theorem l260_2 : check priceData P260 639 23 15 12 .left .left 3 2 = true := by decide +kernel

theorem checkedLeft260 : checked priceData P260 639 23 15 12 .left .left 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    l260_0,l260_1,l260_2,Bool.and_self]

private theorem r260_0 : check priceData P260 639 23 15 12 .right .plain 3 0 = true := by decide +kernel
private theorem r260_1 : check priceData P260 639 23 15 12 .right .plain 3 1 = true := by decide +kernel
private theorem r260_2 : check priceData P260 639 23 15 12 .right .plain 3 2 = true := by decide +kernel

theorem checkedRight260 : checked priceData P260 639 23 15 12 .right .plain 3 = true := by
  simp only [checked,show List.range 3 = [0, 1, 2] by decide,List.all_cons,List.all_nil,
    r260_0,r260_1,r260_2,Bool.and_self]

end Spencer.Empirical.A269956
