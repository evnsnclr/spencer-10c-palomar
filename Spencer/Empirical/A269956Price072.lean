module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan072

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price072 : chart.good P072 :=
  Cubic.Price.certify chart q072 (by decide) checkedLeft072 checkedRight072

end Spencer.Empirical.A269956
