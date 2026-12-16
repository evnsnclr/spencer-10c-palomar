module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel025

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l207_0 : check priceData P207 703 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l207_1 : check priceData P207 703 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l207_2 : check priceData P207 703 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l207_3 : check priceData P207 703 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l207_4 : check priceData P207 703 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft207 : checked priceData P207 703 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l207_0,l207_1,l207_2,l207_3,l207_4,Bool.and_self]

private theorem r207_0 : check priceData P207 703 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r207_1 : check priceData P207 703 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r207_2 : check priceData P207 703 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r207_3 : check priceData P207 703 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r207_4 : check priceData P207 703 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight207 : checked priceData P207 703 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r207_0,r207_1,r207_2,r207_3,r207_4,Bool.and_self]

end Spencer.Empirical.A269956
