module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan098

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price098 : chart.good P098 :=
  Cubic.Price.certify chart q098 (by decide) checkedLeft098 checkedRight098

end Spencer.Empirical.A269956
