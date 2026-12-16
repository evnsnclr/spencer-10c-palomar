module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan014

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price014 : chart.good P014 :=
  Cubic.Price.certify chart q014 (by decide) checkedLeft014 checkedRight014

end Spencer.Empirical.A269956
