module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan235

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price235 : chart.good P235 :=
  Cubic.Price.certify chart q235 (by decide) checkedLeft235 checkedRight235

end Spencer.Empirical.A269956
