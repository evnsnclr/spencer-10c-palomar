module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan009

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price009 : chart.good P009 :=
  Cubic.Price.certify chart q009 (by decide) checkedLeft009 checkedRight009

end Spencer.Empirical.A269956
