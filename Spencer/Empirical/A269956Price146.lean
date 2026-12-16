module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan146

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price146 : chart.good P146 :=
  Cubic.Price.certify chart q146 (by decide) checkedLeft146 checkedRight146

end Spencer.Empirical.A269956
