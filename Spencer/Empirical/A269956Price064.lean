module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan064

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price064 : chart.good P064 :=
  Cubic.Price.certify chart q064 (by decide) checkedLeft064 checkedRight064

end Spencer.Empirical.A269956
