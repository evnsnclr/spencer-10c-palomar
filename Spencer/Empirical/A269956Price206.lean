module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan206

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price206 : chart.good P206 :=
  Cubic.Price.certify chart q206 (by decide) checkedLeft206 checkedRight206

end Spencer.Empirical.A269956
