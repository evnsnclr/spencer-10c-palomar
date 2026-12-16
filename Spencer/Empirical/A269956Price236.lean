module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan236

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price236 : chart.good P236 :=
  Cubic.Price.certify chart q236 (by decide) checkedLeft236 checkedRight236

end Spencer.Empirical.A269956
