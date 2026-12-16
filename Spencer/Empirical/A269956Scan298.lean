module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel037

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l298_0 : check priceData P298 735 23 15 12 .left .left 4 0 = true := by decide +kernel
private theorem l298_1 : check priceData P298 735 23 15 12 .left .left 4 1 = true := by decide +kernel
private theorem l298_2 : check priceData P298 735 23 15 12 .left .left 4 2 = true := by decide +kernel
private theorem l298_3 : check priceData P298 735 23 15 12 .left .left 4 3 = true := by decide +kernel

theorem checkedLeft298 : checked priceData P298 735 23 15 12 .left .left 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    l298_0,l298_1,l298_2,l298_3,Bool.and_self]

private theorem r298_0 : check priceData P298 735 23 15 12 .right .plain 4 0 = true := by decide +kernel
private theorem r298_1 : check priceData P298 735 23 15 12 .right .plain 4 1 = true := by decide +kernel
private theorem r298_2 : check priceData P298 735 23 15 12 .right .plain 4 2 = true := by decide +kernel
private theorem r298_3 : check priceData P298 735 23 15 12 .right .plain 4 3 = true := by decide +kernel

theorem checkedRight298 : checked priceData P298 735 23 15 12 .right .plain 4 = true := by
  simp only [checked,show List.range 4 = [0, 1, 2, 3] by decide,List.all_cons,List.all_nil,
    r298_0,r298_1,r298_2,r298_3,Bool.and_self]

end Spencer.Empirical.A269956
