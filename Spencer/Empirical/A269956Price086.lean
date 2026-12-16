module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan086

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price086 : chart.good P086 :=
  Cubic.Price.certify chart q086 (by decide) checkedLeft086 checkedRight086

end Spencer.Empirical.A269956
