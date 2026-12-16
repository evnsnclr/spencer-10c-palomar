module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan151

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price151 : chart.good P151 :=
  Cubic.Price.certify chart q151 (by decide) checkedLeft151 checkedRight151

end Spencer.Empirical.A269956
