module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan230

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price230 : chart.good P230 :=
  Cubic.Price.certify chart q230 (by decide) checkedLeft230 checkedRight230

end Spencer.Empirical.A269956
