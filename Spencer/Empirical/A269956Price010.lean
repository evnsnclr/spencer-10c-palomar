module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan010

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price010 : chart.good P010 :=
  Cubic.Price.certify chart q010 (by decide) checkedLeft010 checkedRight010

end Spencer.Empirical.A269956
