module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan184

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price184 : chart.good P184 :=
  Cubic.Price.certify chart q184 (by decide) checkedLeft184 checkedRight184

end Spencer.Empirical.A269956
