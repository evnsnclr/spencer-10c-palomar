module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan020

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price020 : chart.good P020 :=
  Cubic.Price.certify chart q020 (by decide) checkedLeft020 checkedRight020

end Spencer.Empirical.A269956
