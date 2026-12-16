module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan290

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price290 : chart.good P290 :=
  Cubic.Price.certify chart q290 (by decide) checkedLeft290 checkedRight290

end Spencer.Empirical.A269956
