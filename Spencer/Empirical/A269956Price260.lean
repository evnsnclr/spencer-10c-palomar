module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan260

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price260 : chart.good P260 :=
  Cubic.Price.certify chart q260 (by decide) checkedLeft260 checkedRight260

end Spencer.Empirical.A269956
