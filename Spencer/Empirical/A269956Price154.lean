module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan154

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price154 : chart.good P154 :=
  Cubic.Price.certify chart q154 (by decide) checkedLeft154 checkedRight154

end Spencer.Empirical.A269956
