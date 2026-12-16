module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan245

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price245 : chart.good P245 :=
  Cubic.Price.certify chart q245 (by decide) checkedLeft245 checkedRight245

end Spencer.Empirical.A269956
