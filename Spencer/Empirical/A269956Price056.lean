module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan056

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price056 : chart.good P056 :=
  Cubic.Price.certify chart q056 (by decide) checkedLeft056 checkedRight056

end Spencer.Empirical.A269956
