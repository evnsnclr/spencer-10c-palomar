module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan063

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price063 : chart.good P063 :=
  Cubic.Price.certify chart q063 (by decide) checkedLeft063 checkedRight063

end Spencer.Empirical.A269956
