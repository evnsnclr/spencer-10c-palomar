module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan041

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price041 : chart.good P041 :=
  Cubic.Price.certify chart q041 (by decide) checkedLeft041 checkedRight041

end Spencer.Empirical.A269956
