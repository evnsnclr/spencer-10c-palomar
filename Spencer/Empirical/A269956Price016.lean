module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan016

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price016 : chart.good P016 :=
  Cubic.Price.certify chart q016 (by decide) checkedLeft016 checkedRight016

end Spencer.Empirical.A269956
