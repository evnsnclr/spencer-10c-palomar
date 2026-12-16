module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan118

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price118 : chart.good P118 :=
  Cubic.Price.certify chart q118 (by decide) checkedLeft118 checkedRight118

end Spencer.Empirical.A269956
