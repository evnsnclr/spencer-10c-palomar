module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan296

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price296 : chart.good P296 :=
  Cubic.Price.certify chart q296 (by decide) checkedLeft296 checkedRight296

end Spencer.Empirical.A269956
