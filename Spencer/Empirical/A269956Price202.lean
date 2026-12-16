module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan202

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price202 : chart.good P202 :=
  Cubic.Price.certify chart q202 (by decide) checkedLeft202 checkedRight202

end Spencer.Empirical.A269956
