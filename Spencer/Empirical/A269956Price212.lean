module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan212

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price212 : chart.good P212 :=
  Cubic.Price.certify chart q212 (by decide) checkedLeft212 checkedRight212

end Spencer.Empirical.A269956
