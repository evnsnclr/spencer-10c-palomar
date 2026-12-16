module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan087

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price087 : chart.good P087 :=
  Cubic.Price.certify chart q087 (by decide) checkedLeft087 checkedRight087

end Spencer.Empirical.A269956
