module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan110

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price110 : chart.good P110 :=
  Cubic.Price.certify chart q110 (by decide) checkedLeft110 checkedRight110

end Spencer.Empirical.A269956
