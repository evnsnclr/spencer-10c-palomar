module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan295

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price295 : chart.good P295 :=
  Cubic.Price.certify chart q295 (by decide) checkedLeft295 checkedRight295

end Spencer.Empirical.A269956
