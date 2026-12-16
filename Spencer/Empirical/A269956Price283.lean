module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan283

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price283 : chart.good P283 :=
  Cubic.Price.certify chart q283 (by decide) checkedLeft283 checkedRight283

end Spencer.Empirical.A269956
