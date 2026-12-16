module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan156

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price156 : chart.good P156 :=
  Cubic.Price.certify chart q156 (by decide) checkedLeft156 checkedRight156

end Spencer.Empirical.A269956
