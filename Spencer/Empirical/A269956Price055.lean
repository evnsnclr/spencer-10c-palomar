module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan055

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price055 : chart.good P055 :=
  Cubic.Price.certify chart q055 (by decide) checkedLeft055 checkedRight055

end Spencer.Empirical.A269956
