module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan133

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price133 : chart.good P133 :=
  Cubic.Price.certify chart q133 (by decide) checkedLeft133 checkedRight133

end Spencer.Empirical.A269956
