module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan249

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price249 : chart.good P249 :=
  Cubic.Price.certify chart q249 (by decide) checkedLeft249 checkedRight249

end Spencer.Empirical.A269956
