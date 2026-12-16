module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan171

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price171 : chart.good P171 :=
  Cubic.Price.certify chart q171 (by decide) checkedLeft171 checkedRight171

end Spencer.Empirical.A269956
