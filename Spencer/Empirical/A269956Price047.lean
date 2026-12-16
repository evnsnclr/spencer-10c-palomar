module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan047

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price047 : chart.good P047 :=
  Cubic.Price.certify chart q047 (by decide) checkedLeft047 checkedRight047

end Spencer.Empirical.A269956
