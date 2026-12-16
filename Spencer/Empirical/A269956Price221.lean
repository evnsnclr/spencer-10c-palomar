module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan221

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price221 : chart.good P221 :=
  Cubic.Price.certify chart q221 (by decide) checkedLeft221 checkedRight221

end Spencer.Empirical.A269956
