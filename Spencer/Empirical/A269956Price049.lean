module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan049

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price049 : chart.good P049 :=
  Cubic.Price.certify chart q049 (by decide) checkedLeft049 checkedRight049

end Spencer.Empirical.A269956
