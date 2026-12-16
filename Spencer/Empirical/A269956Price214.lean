module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan214

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price214 : chart.good P214 :=
  Cubic.Price.certify chart q214 (by decide) checkedLeft214 checkedRight214

end Spencer.Empirical.A269956
