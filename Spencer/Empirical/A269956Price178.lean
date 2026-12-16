module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan178

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price178 : chart.good P178 :=
  Cubic.Price.certify chart q178 (by decide) checkedLeft178 checkedRight178

end Spencer.Empirical.A269956
