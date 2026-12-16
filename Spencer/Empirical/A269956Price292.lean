module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan292

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price292 : chart.good P292 :=
  Cubic.Price.certify chart q292 (by decide) checkedLeft292 checkedRight292

end Spencer.Empirical.A269956
