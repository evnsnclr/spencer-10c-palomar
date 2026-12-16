module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan224

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price224 : chart.good P224 :=
  Cubic.Price.certify chart q224 (by decide) checkedLeft224 checkedRight224

end Spencer.Empirical.A269956
