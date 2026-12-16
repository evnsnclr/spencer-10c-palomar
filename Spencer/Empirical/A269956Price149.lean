module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan149

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price149 : chart.good P149 :=
  Cubic.Price.certify chart q149 (by decide) checkedLeft149 checkedRight149

end Spencer.Empirical.A269956
