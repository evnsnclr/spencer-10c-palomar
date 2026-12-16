module

public import Spencer.Empirical.A269956Data
public import Spencer.Empirical.CubicPanel

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

def priceData : Source :=
  ⟨Lnum,hnum,gnum,jnum,pnum,545931497,2404068503,10000000000,100000000000000,24040685030000,by decide,by decide,by decide,by decide⟩

noncomputable def chart : Chart priceData where
  lo := lo
  Δ := Δ
  D := D
  hlo := by norm_num [priceData,lo]
  hΔ := by norm_num [priceData,Δ]
  hr := by norm_num [lo,Δ]
  hd := by norm_num [priceData,D]
  hdv := by norm_num [priceData,D,Δ]

end Spencer.Empirical.A269956
