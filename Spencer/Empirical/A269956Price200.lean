module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan200

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price200 : chart.good P200 :=
  Cubic.Price.certify chart q200 (by decide) checkedLeft200 checkedRight200

end Spencer.Empirical.A269956
