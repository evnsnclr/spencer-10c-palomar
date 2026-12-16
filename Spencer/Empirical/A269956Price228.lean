module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan228

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price228 : chart.good P228 :=
  Cubic.Price.certify chart q228 (by decide) checkedLeft228 checkedRight228

end Spencer.Empirical.A269956
