module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel034

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l279_0 : check priceData P279 639 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l279_1 : check priceData P279 639 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l279_2 : check priceData P279 639 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l279_3 : check priceData P279 639 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft279 : checked priceData P279 639 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l279_0,l279_1,l279_2,l279_3,Bool.and_self]

private theorem r279_0 : check priceData P279 639 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r279_1 : check priceData P279 639 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r279_2 : check priceData P279 639 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r279_3 : check priceData P279 639 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight279 : checked priceData P279 639 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r279_0,r279_1,r279_2,r279_3,Bool.and_self]

end Spencer.Empirical.A269956
