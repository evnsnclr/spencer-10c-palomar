module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan175

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price175 : chart.good P175 :=
  Cubic.Price.certify chart q175 (by decide) checkedLeft175 checkedRight175

end Spencer.Empirical.A269956
