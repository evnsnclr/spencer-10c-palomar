module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan114

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price114 : chart.good P114 :=
  Cubic.Price.certify chart q114 (by decide) checkedLeft114 checkedRight114

end Spencer.Empirical.A269956
