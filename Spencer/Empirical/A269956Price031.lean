module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan031

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price031 : chart.good P031 :=
  Cubic.Price.certify chart q031 (by decide) checkedLeft031 checkedRight031

end Spencer.Empirical.A269956
