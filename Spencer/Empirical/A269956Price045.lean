module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan045

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price045 : chart.good P045 :=
  Cubic.Price.certify chart q045 (by decide) checkedLeft045 checkedRight045

end Spencer.Empirical.A269956
