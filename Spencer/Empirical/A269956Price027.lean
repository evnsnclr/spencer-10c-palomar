module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan027

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price027 : chart.good P027 :=
  Cubic.Price.certify chart q027 (by decide) checkedLeft027 checkedRight027

end Spencer.Empirical.A269956
