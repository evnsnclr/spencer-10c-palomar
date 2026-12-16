module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan011

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price011 : chart.good P011 :=
  Cubic.Price.certify chart q011 (by decide) checkedLeft011 checkedRight011

end Spencer.Empirical.A269956
