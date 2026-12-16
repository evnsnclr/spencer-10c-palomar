module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan150

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price150 : chart.good P150 :=
  Cubic.Price.certify chart q150 (by decide) checkedLeft150 checkedRight150

end Spencer.Empirical.A269956
