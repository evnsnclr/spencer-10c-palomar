module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan084

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price084 : chart.good P084 :=
  Cubic.Price.certify chart q084 (by decide) checkedLeft084 checkedRight084

end Spencer.Empirical.A269956
