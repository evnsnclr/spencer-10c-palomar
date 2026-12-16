module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan119

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price119 : chart.good P119 :=
  Cubic.Price.certify chart q119 (by decide) checkedLeft119 checkedRight119

end Spencer.Empirical.A269956
