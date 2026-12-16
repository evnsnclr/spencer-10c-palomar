module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan017

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price017 : chart.good P017 :=
  Cubic.Price.certify chart q017 (by decide) checkedLeft017 checkedRight017

end Spencer.Empirical.A269956
