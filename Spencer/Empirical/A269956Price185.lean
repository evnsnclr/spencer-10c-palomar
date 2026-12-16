module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan185

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price185 : chart.good P185 :=
  Cubic.Price.certify chart q185 (by decide) checkedLeft185 checkedRight185

end Spencer.Empirical.A269956
