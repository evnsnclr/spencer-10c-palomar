module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan079

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price079 : chart.good P079 :=
  Cubic.Price.certify chart q079 (by decide) checkedLeft079 checkedRight079

end Spencer.Empirical.A269956
