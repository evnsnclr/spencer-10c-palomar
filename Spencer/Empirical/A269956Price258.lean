module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan258

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price258 : chart.good P258 :=
  Cubic.Price.certify chart q258 (by decide) checkedLeft258 checkedRight258

end Spencer.Empirical.A269956
