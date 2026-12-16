module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan243

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price243 : chart.good P243 :=
  Cubic.Price.certify chart q243 (by decide) checkedLeft243 checkedRight243

end Spencer.Empirical.A269956
