module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan265

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price265 : chart.good P265 :=
  Cubic.Price.certify chart q265 (by decide) checkedLeft265 checkedRight265

end Spencer.Empirical.A269956
