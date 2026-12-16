module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan152

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price152 : chart.good P152 :=
  Cubic.Price.certify chart q152 (by decide) checkedLeft152 checkedRight152

end Spencer.Empirical.A269956
