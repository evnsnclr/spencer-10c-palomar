module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan000

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price000 : chart.good P000 :=
  Cubic.Price.certify chart q000 (by decide) checkedLeft000 checkedRight000

end Spencer.Empirical.A269956
