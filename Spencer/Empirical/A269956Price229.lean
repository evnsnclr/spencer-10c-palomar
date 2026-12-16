module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan229

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price229 : chart.good P229 :=
  Cubic.Price.certify chart q229 (by decide) checkedLeft229 checkedRight229

end Spencer.Empirical.A269956
