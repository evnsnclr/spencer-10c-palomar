module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan137

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price137 : chart.good P137 :=
  Cubic.Price.certify chart q137 (by decide) checkedLeft137 checkedRight137

end Spencer.Empirical.A269956
