module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan207

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price207 : chart.good P207 :=
  Cubic.Price.certify chart q207 (by decide) checkedLeft207 checkedRight207

end Spencer.Empirical.A269956
