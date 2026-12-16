module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan278

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price278 : chart.good P278 :=
  Cubic.Price.certify chart q278 (by decide) checkedLeft278 checkedRight278

end Spencer.Empirical.A269956
