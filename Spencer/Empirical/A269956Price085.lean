module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan085

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price085 : chart.good P085 :=
  Cubic.Price.certify chart q085 (by decide) checkedLeft085 checkedRight085

end Spencer.Empirical.A269956
