module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan124

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price124 : chart.good P124 :=
  Cubic.Price.certify chart q124 (by decide) checkedLeft124 checkedRight124

end Spencer.Empirical.A269956
