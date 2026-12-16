module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan128

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price128 : chart.good P128 :=
  Cubic.Price.certify chart q128 (by decide) checkedLeft128 checkedRight128

end Spencer.Empirical.A269956
