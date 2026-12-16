module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan111

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price111 : chart.good P111 :=
  Cubic.Price.certify chart q111 (by decide) checkedLeft111 checkedRight111

end Spencer.Empirical.A269956
