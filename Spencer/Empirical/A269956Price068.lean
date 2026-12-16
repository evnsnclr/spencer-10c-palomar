module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan068

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price068 : chart.good P068 :=
  Cubic.Price.certify chart q068 (by decide) checkedLeft068 checkedRight068

end Spencer.Empirical.A269956
