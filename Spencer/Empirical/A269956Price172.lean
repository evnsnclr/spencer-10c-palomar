module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan172

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price172 : chart.good P172 :=
  Cubic.Price.certify chart q172 (by decide) checkedLeft172 checkedRight172

end Spencer.Empirical.A269956
