module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan161

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price161 : chart.good P161 :=
  Cubic.Price.certify chart q161 (by decide) checkedLeft161 checkedRight161

end Spencer.Empirical.A269956
