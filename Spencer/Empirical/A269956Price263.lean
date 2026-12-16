module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan263

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price263 : chart.good P263 :=
  Cubic.Price.certify chart q263 (by decide) checkedLeft263 checkedRight263

end Spencer.Empirical.A269956
