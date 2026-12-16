module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan270

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price270 : chart.good P270 :=
  Cubic.Price.certify chart q270 (by decide) checkedLeft270 checkedRight270

end Spencer.Empirical.A269956
