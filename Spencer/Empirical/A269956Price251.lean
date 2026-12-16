module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan251

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price251 : chart.good P251 :=
  Cubic.Price.certify chart q251 (by decide) checkedLeft251 checkedRight251

end Spencer.Empirical.A269956
