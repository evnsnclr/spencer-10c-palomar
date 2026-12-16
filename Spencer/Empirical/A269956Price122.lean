module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan122

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price122 : chart.good P122 :=
  Cubic.Price.certify chart q122 (by decide) checkedLeft122 checkedRight122

end Spencer.Empirical.A269956
