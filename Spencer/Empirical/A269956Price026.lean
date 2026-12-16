module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan026

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price026 : chart.good P026 :=
  Cubic.Price.certify chart q026 (by decide) checkedLeft026 checkedRight026

end Spencer.Empirical.A269956
