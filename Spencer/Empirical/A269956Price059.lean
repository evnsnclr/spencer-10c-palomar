module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan059

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price059 : chart.good P059 :=
  Cubic.Price.certify chart q059 (by decide) checkedLeft059 checkedRight059

end Spencer.Empirical.A269956
