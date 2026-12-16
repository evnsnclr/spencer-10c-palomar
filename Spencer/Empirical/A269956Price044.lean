module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan044

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price044 : chart.good P044 :=
  Cubic.Price.certify chart q044 (by decide) checkedLeft044 checkedRight044

end Spencer.Empirical.A269956
