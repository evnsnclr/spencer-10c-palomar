module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan083

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price083 : chart.good P083 :=
  Cubic.Price.certify chart q083 (by decide) checkedLeft083 checkedRight083

end Spencer.Empirical.A269956
