module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan261

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price261 : chart.good P261 :=
  Cubic.Price.certify chart q261 (by decide) checkedLeft261 checkedRight261

end Spencer.Empirical.A269956
