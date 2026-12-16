module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan162

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price162 : chart.good P162 :=
  Cubic.Price.certify chart q162 (by decide) checkedLeft162 checkedRight162

end Spencer.Empirical.A269956
