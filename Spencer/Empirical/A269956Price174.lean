module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan174

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price174 : chart.good P174 :=
  Cubic.Price.certify chart q174 (by decide) checkedLeft174 checkedRight174

end Spencer.Empirical.A269956
