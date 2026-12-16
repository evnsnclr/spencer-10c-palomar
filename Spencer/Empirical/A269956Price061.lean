module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan061

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price061 : chart.good P061 :=
  Cubic.Price.certify chart q061 (by decide) checkedLeft061 checkedRight061

end Spencer.Empirical.A269956
