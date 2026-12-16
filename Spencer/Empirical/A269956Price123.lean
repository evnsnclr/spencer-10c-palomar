module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan123

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price123 : chart.good P123 :=
  Cubic.Price.certify chart q123 (by decide) checkedLeft123 checkedRight123

end Spencer.Empirical.A269956
