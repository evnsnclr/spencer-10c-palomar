module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan168

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price168 : chart.good P168 :=
  Cubic.Price.certify chart q168 (by decide) checkedLeft168 checkedRight168

end Spencer.Empirical.A269956
