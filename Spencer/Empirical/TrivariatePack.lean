module

public import Spencer.Empirical.TrivariateBox

@[expose] public section

/-! # Projective encodings of a complete three-dimensional table -/
namespace Spencer.Empirical.Trivariate
open Spencer.Global Spencer.Global.Bivar Spencer.Global.Bivar.Packed

structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  s : ℤ
  t : ℤ

def Point.Pos (p : Point) := 0 < p.y ∧ 0 < p.w ∧ 0 < p.t

namespace Box

variable (C : Box)

def stride (n m : ℕ) (R : ℤ) := R^((m+2)*(n+2))

def point (n m : ℕ) (R : ℤ) : Point where
  x := C.a + R^(m+2)*C.b
  y := C.d + R^(m+2)*C.d
  z := C.e + R*C.f
  w := C.g + R*C.g
  s := C.h + stride n m R*C.i
  t := C.j + stride n m R*C.j

theorem point_pos (hC : C.Valid) (n m : ℕ) {R : ℤ} (hR : 0 < R) :
    (C.point n m R).Pos := by
  obtain ⟨ha,hab,hb,he,hef,hf,hh,hhi,hi⟩ := hC
  have hd : 0 < C.d := by omega
  have hg : 0 < C.g := by omega
  have hj : 0 < C.j := by omega
  simp only [Point.Pos,point,stride]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem block_encode (hC : C.Valid) {p : B} {n m : ℕ} (hp : shape n m p)
    {R : ℤ} (hR : 0 < R) :
    let A := C.point n m R
    (encode R (C.block n m p):ℝ) =
      eval p (A.x/A.y) (A.z/A.w) * (A.y:ℝ)^(n+1) * (A.w:ℝ)^(m+1) := by
  let F : Circuit := {
    poly := p, n := n+1, m := m+1, bound := total p
    run x y z w := Packed.hom x y (n+1) (image z w (m+1) p)
    height := hp.1, fits := hp.2, wm := by omega, norm := le_rfl
    spec := fun x y z w hy hw => homogeneous_eval x y z w hy hw _ _ _ hp.1 hp.2 }
  have ⟨hy,hw,_⟩ := C.point_pos hC n m hR
  obtain ⟨ha,hab,hb,he,hef,hf,_⟩ := hC
  have hd : 0 < C.d := by omega
  have hg : 0 < C.g := by omega
  let A := C.point n m R
  have h : encode R (C.block n m p) = F.run A.x A.y A.z A.w :=
    Circuit.full_encode _ _ _ _ _ _ _ hd hg hR F
  rw [h]
  exact F.spec _ _ _ _ hy hw

theorem combine (D S K a b : ℝ) (hD : 0 < D) (n : ℕ) :
    a*K + S*(D^n/D*K*b) = D^(n+1)/D*K*(a*(1/D)^n + S/D*b) := by
  rw [pow_succ,div_pow,one_pow]
  field_simp

theorem flat_encode (hC : C.Valid) {p : T} {n m : ℕ} (hp : Fits2 n m p)
    {R : ℤ} (hR : 0 < R) :
    let A := C.point n m R
    let S : ℝ := stride n m R
    let D := 1+S
    (encode R (C.flat n m p):ℝ) = D^p.length/D*((A.y:ℝ)^(n+1)*(A.w:ℝ)^(m+1))*
      hv p (S/D) (1/D) (A.x/A.y) (A.z/A.w) := by
  dsimp only
  induction p with
  | nil => simp [flat,encode,hv]
  | cons c p ih =>
    have hc : shape n m c := hp c (by simp)
    rw [flat,encode_cat,C.block_length hc,Int.cast_add,Int.cast_mul,
      C.block_encode hC hc hR,ih (fun t ht => hp t (by simp [ht])),List.length_cons,hv,mul_assoc]
    exact combine _ _ _ _ _ (by unfold stride; positivity) _

theorem whole_encode (hC : C.Valid) {p : T} {n m k : ℕ}
    (hp : Fits2 n m p) (hl : p.length ≤ k+1) {R : ℤ} (hR : 0 < R) :
    let A := C.point n m R
    (encode R (C.whole n m k p):ℝ) =
      value p (A.x/A.y) (A.z/A.w) (A.s/A.t) *
      (A.y:ℝ)^(n+1) * (A.w:ℝ)^(m+1) * (A.t:ℝ)^(k+1) := by
  let A := C.point n m R
  let S : ℝ := stride n m R
  let D := 1+S
  have hD : 0 < D := by unfold D S stride; positivity
  have he : S/D + 1/D = 1 := by rw [← add_div,add_comm S 1]; exact div_self hD.ne'
  obtain ⟨_,_,_,_,_,_,hh,hhi,hi⟩ := show C.Valid from hC
  have hj : 0 < (C.j:ℝ) := by exact_mod_cast (show 0 < C.j by omega)
  have ht : (A.t:ℝ) = C.j*D := by
    change ((C.j + stride n m R * C.j:ℤ):ℝ) = _
    rw [Int.cast_add,Int.cast_mul]
    unfold D S; ring
  have hs : ((C.h:ℝ)*(1/D) + C.i*(S/D))/C.j = A.s/A.t := by
    rw [ht]
    change _ = ((C.h + stride n m R * C.i:ℤ):ℝ) / _
    rw [Int.cast_add,Int.cast_mul]
    change _ = ((C.h:ℝ) + S*C.i) / _
    field_simp
  rw [whole,C.flat_encode hC ((fits_padT hp k).transformed _ _ _) hR,length_transform3,
    hv_transform3 _ _ _ _ _ _ _ _ he hj,length_padT hl,value_padT,hs]
  dsimp only
  rw [show ((C.point n m R).t:ℝ) = _ from ht,mul_pow,pow_succ D]
  rw [show 1 + (stride n m R:ℝ) = D by rfl,show (C.point n m R).s = A.s by rfl]
  field_simp

end Box
end Spencer.Empirical.Trivariate
