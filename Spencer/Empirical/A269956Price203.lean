module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan203

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price203 : chart.good P203 :=
  Cubic.Price.certify chart q203 (by decide) checkedLeft203 checkedRight203

end Spencer.Empirical.A269956
