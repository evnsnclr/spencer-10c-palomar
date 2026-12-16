module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan023

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price023 : chart.good P023 :=
  Cubic.Price.certify chart q023 (by decide) checkedLeft023 checkedRight023

end Spencer.Empirical.A269956
