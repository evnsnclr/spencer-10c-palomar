module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan153

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price153 : chart.good P153 :=
  Cubic.Price.certify chart q153 (by decide) checkedLeft153 checkedRight153

end Spencer.Empirical.A269956
