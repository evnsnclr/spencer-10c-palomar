module

public import Spencer.Empirical.CubicModel
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel004

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

private theorem l034_0 : check priceData P034 767 23 15 12 .left .left 7 0 = true := by decide +kernel
private theorem l034_1 : check priceData P034 767 23 15 12 .left .left 7 1 = true := by decide +kernel
private theorem l034_2 : check priceData P034 767 23 15 12 .left .left 7 2 = true := by decide +kernel
private theorem l034_3 : check priceData P034 767 23 15 12 .left .left 7 3 = true := by decide +kernel
private theorem l034_4 : check priceData P034 767 23 15 12 .left .left 7 4 = true := by decide +kernel
private theorem l034_5 : check priceData P034 767 23 15 12 .left .left 7 5 = true := by decide +kernel
private theorem l034_6 : check priceData P034 767 23 15 12 .left .left 7 6 = true := by decide +kernel

theorem checkedLeft034 : checked priceData P034 767 23 15 12 .left .left 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    l034_0,l034_1,l034_2,l034_3,l034_4,l034_5,l034_6,Bool.and_self]

private theorem r034_0 : check priceData P034 767 23 15 12 .right .plain 7 0 = true := by decide +kernel
private theorem r034_1 : check priceData P034 767 23 15 12 .right .plain 7 1 = true := by decide +kernel
private theorem r034_2 : check priceData P034 767 23 15 12 .right .plain 7 2 = true := by decide +kernel
private theorem r034_3 : check priceData P034 767 23 15 12 .right .plain 7 3 = true := by decide +kernel
private theorem r034_4 : check priceData P034 767 23 15 12 .right .plain 7 4 = true := by decide +kernel
private theorem r034_5 : check priceData P034 767 23 15 12 .right .plain 7 5 = true := by decide +kernel
private theorem r034_6 : check priceData P034 767 23 15 12 .right .plain 7 6 = true := by decide +kernel

theorem checkedRight034 : checked priceData P034 767 23 15 12 .right .plain 7 = true := by
  simp only [checked,show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide,List.all_cons,List.all_nil,
    r034_0,r034_1,r034_2,r034_3,r034_4,r034_5,r034_6,Bool.and_self]

end Spencer.Empirical.A269956
