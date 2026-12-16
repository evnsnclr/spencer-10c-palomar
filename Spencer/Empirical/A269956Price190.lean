module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan190

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price190 : chart.good P190 :=
  Cubic.Price.certify chart q190 (by decide) checkedLeft190 checkedRight190

end Spencer.Empirical.A269956
