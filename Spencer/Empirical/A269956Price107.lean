module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan107

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price107 : chart.good P107 :=
  Cubic.Price.certify chart q107 (by decide) checkedLeft107 checkedRight107

end Spencer.Empirical.A269956
