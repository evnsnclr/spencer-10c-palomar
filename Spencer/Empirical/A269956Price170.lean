module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan170

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price170 : chart.good P170 :=
  Cubic.Price.certify chart q170 (by decide) checkedLeft170 checkedRight170

end Spencer.Empirical.A269956
