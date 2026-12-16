module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan164

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price164 : chart.good P164 :=
  Cubic.Price.certify chart q164 (by decide) checkedLeft164 checkedRight164

end Spencer.Empirical.A269956
