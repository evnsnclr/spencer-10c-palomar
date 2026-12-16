module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel012

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l097_0 : check priceData P097 671 23 15 12 .left .left 5 0 = true := by decide +kernel
private theorem l097_1 : check priceData P097 671 23 15 12 .left .left 5 1 = true := by decide +kernel
private theorem l097_2 : check priceData P097 671 23 15 12 .left .left 5 2 = true := by decide +kernel
private theorem l097_3 : check priceData P097 671 23 15 12 .left .left 5 3 = true := by decide +kernel
private theorem l097_4 : check priceData P097 671 23 15 12 .left .left 5 4 = true := by decide +kernel

theorem checkedLeft097 : checked priceData P097 671 23 15 12 .left .left 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    l097_0,l097_1,l097_2,l097_3,l097_4,Bool.and_self]

private theorem r097_0 : check priceData P097 671 23 15 12 .right .plain 5 0 = true := by decide +kernel
private theorem r097_1 : check priceData P097 671 23 15 12 .right .plain 5 1 = true := by decide +kernel
private theorem r097_2 : check priceData P097 671 23 15 12 .right .plain 5 2 = true := by decide +kernel
private theorem r097_3 : check priceData P097 671 23 15 12 .right .plain 5 3 = true := by decide +kernel
private theorem r097_4 : check priceData P097 671 23 15 12 .right .plain 5 4 = true := by decide +kernel

theorem checkedRight097 : checked priceData P097 671 23 15 12 .right .plain 5 = true := by
  simp only [checked,show List.range 5 = [0, 1, 2, 3, 4] by decide,List.all_cons,List.all_nil,
    r097_0,r097_1,r097_2,r097_3,r097_4,Bool.and_self]

end Spencer.Empirical.A269956
