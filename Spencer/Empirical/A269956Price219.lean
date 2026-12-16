module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan219

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price219 : chart.good P219 :=
  Cubic.Price.certify chart q219 (by decide) checkedLeft219 checkedRight219

end Spencer.Empirical.A269956
