module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan129

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price129 : chart.good P129 :=
  Cubic.Price.certify chart q129 (by decide) checkedLeft129 checkedRight129

end Spencer.Empirical.A269956
