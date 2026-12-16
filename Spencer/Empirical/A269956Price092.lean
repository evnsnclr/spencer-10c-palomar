module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan092

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price092 : chart.good P092 :=
  Cubic.Price.certify chart q092 (by decide) checkedLeft092 checkedRight092

end Spencer.Empirical.A269956
