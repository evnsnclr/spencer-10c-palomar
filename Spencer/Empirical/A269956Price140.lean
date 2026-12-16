module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan140

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price140 : chart.good P140 :=
  Cubic.Price.certify chart q140 (by decide) checkedLeft140 checkedRight140

end Spencer.Empirical.A269956
