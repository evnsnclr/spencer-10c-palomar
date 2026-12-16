module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan194

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price194 : chart.good P194 :=
  Cubic.Price.certify chart q194 (by decide) checkedLeft194 checkedRight194

end Spencer.Empirical.A269956
