module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan141

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price141 : chart.good P141 :=
  Cubic.Price.certify chart q141 (by decide) checkedLeft141 checkedRight141

end Spencer.Empirical.A269956
