module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan081

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price081 : chart.good P081 :=
  Cubic.Price.certify chart q081 (by decide) checkedLeft081 checkedRight081

end Spencer.Empirical.A269956
