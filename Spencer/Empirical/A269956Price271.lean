module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan271

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price271 : chart.good P271 :=
  Cubic.Price.certify chart q271 (by decide) checkedLeft271 checkedRight271

end Spencer.Empirical.A269956
