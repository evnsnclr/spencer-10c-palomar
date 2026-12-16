module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan303

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price303 : chart.good P303 :=
  Cubic.Price.certify chart q303 (by decide) checkedLeft303 checkedRight303

end Spencer.Empirical.A269956
