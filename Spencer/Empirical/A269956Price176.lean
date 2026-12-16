module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan176

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price176 : chart.good P176 :=
  Cubic.Price.certify chart q176 (by decide) checkedLeft176 checkedRight176

end Spencer.Empirical.A269956
