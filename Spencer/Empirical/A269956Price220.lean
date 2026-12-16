module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan220

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price220 : chart.good P220 :=
  Cubic.Price.certify chart q220 (by decide) checkedLeft220 checkedRight220

end Spencer.Empirical.A269956
