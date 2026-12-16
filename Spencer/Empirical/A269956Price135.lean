module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan135

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price135 : chart.good P135 :=
  Cubic.Price.certify chart q135 (by decide) checkedLeft135 checkedRight135

end Spencer.Empirical.A269956
