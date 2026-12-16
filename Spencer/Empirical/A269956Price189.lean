module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan189

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price189 : chart.good P189 :=
  Cubic.Price.certify chart q189 (by decide) checkedLeft189 checkedRight189

end Spencer.Empirical.A269956
