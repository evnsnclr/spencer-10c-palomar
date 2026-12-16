module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan254

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price254 : chart.good P254 :=
  Cubic.Price.certify chart q254 (by decide) checkedLeft254 checkedRight254

end Spencer.Empirical.A269956
