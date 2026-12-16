module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan136

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price136 : chart.good P136 :=
  Cubic.Price.certify chart q136 (by decide) checkedLeft136 checkedRight136

end Spencer.Empirical.A269956
