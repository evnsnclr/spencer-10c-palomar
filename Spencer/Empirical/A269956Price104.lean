module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan104

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price104 : chart.good P104 :=
  Cubic.Price.certify chart q104 (by decide) checkedLeft104 checkedRight104

end Spencer.Empirical.A269956
