module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan196

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price196 : chart.good P196 :=
  Cubic.Price.certify chart q196 (by decide) checkedLeft196 checkedRight196

end Spencer.Empirical.A269956
