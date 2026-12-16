module

public import Spencer.Legendre.P15Major

@[expose] public section

/-! # Combining the scalar profile checks and the moving inequalities -/

open Set
namespace Spencer.Legendre.P15
open Global.R295 (rule295Vertex)

theorem compact_of
    (hs : ∀ e ∈ Icc (-E) E, ∀ t ∈ Icc a b, 0 < (raw.truncate l).S e t)
    (hw : ∀ e ∈ Icc (-E) E, ∀ t ∈ Icc a b, 0 < (raw.truncate l).ddY e t)
    (hp : (raw.truncate l).priceBounds a b k E) :
    Compact raw a b l k E rule295Vertex where
  a_pos := by norm_num [a]
  E_pos := by norm_num [E]
  E_small := by norm_num [E]
  a_mid := by norm_num [a,rule295Vertex,Global.Tilt.rule295]
  mid_b := by norm_num [b,rule295Vertex,Global.Tilt.rule295]
  l_b := by norm_num [l,b]
  k_pos := by norm_num [k]
  kb := by norm_num [k,b]
  dp := dp
  ddp := ddp
  du := du
  ddu := ddu
  u_zero := u_zero
  du_zero := du_zero
  ddu_zero := ddu_zero
  dh := dh
  ddh := ddh
  h_zero := h_zero
  dh_zero := dh_zero
  ddh_zero := ddh_zero
  dj := dj
  ddj := ddj
  j_zero := j_zero
  dj_zero := dj_zero
  ddj_zero := ddj_zero
  p_pos := p_pos
  dp_neg := dp_neg
  join := join
  J_pos := J_pos
  h_bound := h_bound
  dual := dual
  Y_pos := Y_pos
  major := major
  stop := stop
  tail := Compact.tail295
  S_pos := hs
  W_pos := hw
  prices := hp

end Spencer.Legendre.P15
