module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan037

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price037 : chart.good P037 :=
  Cubic.Price.certify chart q037 (by decide) checkedLeft037 checkedRight037

end Spencer.Empirical.A269956
