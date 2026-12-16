module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan231

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price231 : chart.good P231 :=
  Cubic.Price.certify chart q231 (by decide) checkedLeft231 checkedRight231

end Spencer.Empirical.A269956
