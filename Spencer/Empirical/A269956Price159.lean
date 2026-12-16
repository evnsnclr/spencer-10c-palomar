module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan159

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price159 : chart.good P159 :=
  Cubic.Price.certify chart q159 (by decide) checkedLeft159 checkedRight159

end Spencer.Empirical.A269956
