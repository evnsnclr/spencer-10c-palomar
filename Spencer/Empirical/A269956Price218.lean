module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan218

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price218 : chart.good P218 :=
  Cubic.Price.certify chart q218 (by decide) checkedLeft218 checkedRight218

end Spencer.Empirical.A269956
