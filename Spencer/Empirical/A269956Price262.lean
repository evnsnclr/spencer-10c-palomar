module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan262

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price262 : chart.good P262 :=
  Cubic.Price.certify chart q262 (by decide) checkedLeft262 checkedRight262

end Spencer.Empirical.A269956
