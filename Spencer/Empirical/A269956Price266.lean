module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan266

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price266 : chart.good P266 :=
  Cubic.Price.certify chart q266 (by decide) checkedLeft266 checkedRight266

end Spencer.Empirical.A269956
