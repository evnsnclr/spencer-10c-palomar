module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan025

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price025 : chart.good P025 :=
  Cubic.Price.certify chart q025 (by decide) checkedLeft025 checkedRight025

end Spencer.Empirical.A269956
