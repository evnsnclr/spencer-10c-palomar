module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan088

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price088 : chart.good P088 :=
  Cubic.Price.certify chart q088 (by decide) checkedLeft088 checkedRight088

end Spencer.Empirical.A269956
