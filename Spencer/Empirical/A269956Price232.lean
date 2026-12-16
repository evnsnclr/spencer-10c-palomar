module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan232

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price232 : chart.good P232 :=
  Cubic.Price.certify chart q232 (by decide) checkedLeft232 checkedRight232

end Spencer.Empirical.A269956
