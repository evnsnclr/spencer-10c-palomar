module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan032

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price032 : chart.good P032 :=
  Cubic.Price.certify chart q032 (by decide) checkedLeft032 checkedRight032

end Spencer.Empirical.A269956
