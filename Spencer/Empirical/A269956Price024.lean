module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan024

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price024 : chart.good P024 :=
  Cubic.Price.certify chart q024 (by decide) checkedLeft024 checkedRight024

end Spencer.Empirical.A269956
