module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan274

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price274 : chart.good P274 :=
  Cubic.Price.certify chart q274 (by decide) checkedLeft274 checkedRight274

end Spencer.Empirical.A269956
