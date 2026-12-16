module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan298

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price298 : chart.good P298 :=
  Cubic.Price.certify chart q298 (by decide) checkedLeft298 checkedRight298

end Spencer.Empirical.A269956
