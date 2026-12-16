module

public import Spencer.Global.TiltEndpoint
public import Spencer.Global.TiltChecks

@[expose] public section

/-! Six panels of constant tilt, then the unshifted tail. Each of the
thirteen endpoint certificates checks both extreme row coefficients. -/
namespace Spencer.Global.Tilt.Check295
open Spencer.Global.Bent (Poly)
set_option Elab.async false
set_option maxHeartbeats 500000

theorem panel00 : rule295.PanelBound (29697/100000) (1533/1000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check00
  · intro x; norm_num [a00,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b00,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c00,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel01 : rule295.PanelBound (29697/100000) (47281/25000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check01
  · intro x; norm_num [a01,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b01,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c01,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel11 : rule295.PanelBound (7899/50000) (47281/25000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check11
  · intro x; norm_num [a11,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b11,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c11,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel12 : rule295.PanelBound (7899/50000) (205523/100000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check12
  · intro x; norm_num [a12,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b12,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c12,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel22 : rule295.PanelBound (12187/100000) (205523/100000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check22
  · intro x; norm_num [a22,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b22,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c22,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel23 : rule295.PanelBound (12187/100000) (216103/100000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check23
  · intro x; norm_num [a23,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b23,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c23,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel33 : rule295.PanelBound (2519/25000) (216103/100000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check33
  · intro x; norm_num [a33,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b33,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c33,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel34 : rule295.PanelBound (2519/25000) (112963/50000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check34
  · intro x; norm_num [a34,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b34,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c34,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel44 : rule295.PanelBound (33/400) (112963/50000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check44
  · intro x; norm_num [a44,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b44,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c44,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel45 : rule295.PanelBound (33/400) (238601/100000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check45
  · intro x; norm_num [a45,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b45,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c45,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel55 : rule295.PanelBound (5773/100000) (238601/100000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check55
  · intro x; norm_num [a55,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b55,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c55,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel56 : rule295.PanelBound (5773/100000) (261949/100000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check56
  · intro x; norm_num [a56,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b56,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c56,Poly.atR,Bivar.ueval,Rule.R,rule295]

theorem panel66 : rule295.PanelBound (0/1) (261949/100000) := by
  refine panel_bound (by norm_num) (by norm_num) (by norm_num [Rule.kappa,rule295]) ?_ ?_ ?_ check66
  · intro x; norm_num [a66,Poly.atR,Bivar.ueval]
  · intro x; norm_num [b66,Poly.atR,Bivar.ueval,Rule.kappa,rule295]
  · intro x; norm_num [c66,Poly.atR,Bivar.ueval,Rule.R,rule295]

end Spencer.Global.Tilt.Check295
