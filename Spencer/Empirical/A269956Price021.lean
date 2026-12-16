module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan021

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price021 : chart.good P021 :=
  Cubic.Price.certify chart q021 (by decide) checkedLeft021 checkedRight021

end Spencer.Empirical.A269956
