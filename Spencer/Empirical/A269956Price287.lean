module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan287

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price287 : chart.good P287 :=
  Cubic.Price.certify chart q287 (by decide) checkedLeft287 checkedRight287

end Spencer.Empirical.A269956
