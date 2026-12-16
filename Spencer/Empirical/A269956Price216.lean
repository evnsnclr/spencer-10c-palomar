module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan216

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price216 : chart.good P216 :=
  Cubic.Price.certify chart q216 (by decide) checkedLeft216 checkedRight216

end Spencer.Empirical.A269956
