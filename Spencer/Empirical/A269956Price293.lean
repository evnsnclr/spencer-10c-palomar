module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan293

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price293 : chart.good P293 :=
  Cubic.Price.certify chart q293 (by decide) checkedLeft293 checkedRight293

end Spencer.Empirical.A269956
