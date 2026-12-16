module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan239

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price239 : chart.good P239 :=
  Cubic.Price.certify chart q239 (by decide) checkedLeft239 checkedRight239

end Spencer.Empirical.A269956
