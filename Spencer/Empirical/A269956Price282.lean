module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan282

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price282 : chart.good P282 :=
  Cubic.Price.certify chart q282 (by decide) checkedLeft282 checkedRight282

end Spencer.Empirical.A269956
