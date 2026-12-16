module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan103

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price103 : chart.good P103 :=
  Cubic.Price.certify chart q103 (by decide) checkedLeft103 checkedRight103

end Spencer.Empirical.A269956
