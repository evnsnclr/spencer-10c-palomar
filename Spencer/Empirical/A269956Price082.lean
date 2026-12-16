module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan082

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price082 : chart.good P082 :=
  Cubic.Price.certify chart q082 (by decide) checkedLeft082 checkedRight082

end Spencer.Empirical.A269956
