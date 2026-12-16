module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan095

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price095 : chart.good P095 :=
  Cubic.Price.certify chart q095 (by decide) checkedLeft095 checkedRight095

end Spencer.Empirical.A269956
