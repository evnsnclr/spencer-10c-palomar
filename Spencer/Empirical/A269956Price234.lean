module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan234

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price234 : chart.good P234 :=
  Cubic.Price.certify chart q234 (by decide) checkedLeft234 checkedRight234

end Spencer.Empirical.A269956
