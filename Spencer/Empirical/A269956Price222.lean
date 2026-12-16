module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan222

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price222 : chart.good P222 :=
  Cubic.Price.certify chart q222 (by decide) checkedLeft222 checkedRight222

end Spencer.Empirical.A269956
