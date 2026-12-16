module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan113

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price113 : chart.good P113 :=
  Cubic.Price.certify chart q113 (by decide) checkedLeft113 checkedRight113

end Spencer.Empirical.A269956
