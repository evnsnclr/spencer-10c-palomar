module

public import Spencer.Empirical.CubicCertificate
public import Spencer.Empirical.A269956Scan076

@[expose] public section

namespace Spencer.Empirical.A269956

theorem price076 : chart.good P076 :=
  Cubic.Price.certify chart q076 (by decide) checkedLeft076 checkedRight076

end Spencer.Empirical.A269956
