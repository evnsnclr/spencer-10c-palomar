module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan237

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price237 : chart.good P237 :=
  Cubic.Price.certify chart q237 (by decide) checkedLeft237 checkedRight237

end Spencer.Empirical.A269956
