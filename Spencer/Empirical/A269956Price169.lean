module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan169

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price169 : chart.good P169 :=
  Cubic.Price.certify chart q169 (by decide) checkedLeft169 checkedRight169

end Spencer.Empirical.A269956
