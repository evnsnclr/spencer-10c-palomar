module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel017

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l140_0 : check priceData P140 735 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l140_1 : check priceData P140 735 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l140_2 : check priceData P140 735 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l140_3 : check priceData P140 735 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l140_4 : check priceData P140 735 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft140 : checked priceData P140 735 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l140_0,l140_1,l140_2,l140_3,l140_4,Bool.and_self]

private theorem r140_0 : check priceData P140 735 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r140_1 : check priceData P140 735 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r140_2 : check priceData P140 735 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r140_3 : check priceData P140 735 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r140_4 : check priceData P140 735 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight140 : checked priceData P140 735 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r140_0,r140_1,r140_2,r140_3,r140_4,Bool.and_self]

end Spencer.Empirical.A269956
