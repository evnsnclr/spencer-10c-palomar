module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan198

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price198 : chart.good P198 :=
  Cubic.Price.certify chart q198 (by decide) checkedLeft198 checkedRight198

end Spencer.Empirical.A269956
