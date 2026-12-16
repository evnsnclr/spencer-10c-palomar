module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan199

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price199 : chart.good P199 :=
  Cubic.Price.certify chart q199 (by decide) checkedLeft199 checkedRight199

end Spencer.Empirical.A269956
