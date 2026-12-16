module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan120

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price120 : chart.good P120 :=
  Cubic.Price.certify chart q120 (by decide) checkedLeft120 checkedRight120

end Spencer.Empirical.A269956
