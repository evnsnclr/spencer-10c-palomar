module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan211

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price211 : chart.good P211 :=
  Cubic.Price.certify chart q211 (by decide) checkedLeft211 checkedRight211

end Spencer.Empirical.A269956
