module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan058

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price058 : chart.good P058 :=
  Cubic.Price.certify chart q058 (by decide) checkedLeft058 checkedRight058

end Spencer.Empirical.A269956
