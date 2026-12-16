module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan201

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price201 : chart.good P201 :=
  Cubic.Price.certify chart q201 (by decide) checkedLeft201 checkedRight201

end Spencer.Empirical.A269956
