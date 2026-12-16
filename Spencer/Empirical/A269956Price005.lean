module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan005

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price005 : chart.good P005 :=
  Cubic.Price.certify chart q005 (by decide) checkedLeft005 checkedRight005

end Spencer.Empirical.A269956
