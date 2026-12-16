module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan259

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price259 : chart.good P259 :=
  Cubic.Price.certify chart q259 (by decide) checkedLeft259 checkedRight259

end Spencer.Empirical.A269956
