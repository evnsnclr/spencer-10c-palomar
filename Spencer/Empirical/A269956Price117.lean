module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan117

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price117 : chart.good P117 :=
  Cubic.Price.certify chart q117 (by decide) checkedLeft117 checkedRight117

end Spencer.Empirical.A269956
