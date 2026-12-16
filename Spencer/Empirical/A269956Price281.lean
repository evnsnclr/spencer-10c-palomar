module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan281

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price281 : chart.good P281 :=
  Cubic.Price.certify chart q281 (by decide) checkedLeft281 checkedRight281

end Spencer.Empirical.A269956
