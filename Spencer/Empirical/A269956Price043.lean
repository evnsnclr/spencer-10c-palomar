module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan043

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price043 : chart.good P043 :=
  Cubic.Price.certify chart q043 (by decide) checkedLeft043 checkedRight043

end Spencer.Empirical.A269956
