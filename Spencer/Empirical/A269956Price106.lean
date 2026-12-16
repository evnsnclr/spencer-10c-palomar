module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan106

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price106 : chart.good P106 :=
  Cubic.Price.certify chart q106 (by decide) checkedLeft106 checkedRight106

end Spencer.Empirical.A269956
