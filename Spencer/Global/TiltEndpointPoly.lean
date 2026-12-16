module

public import Spencer.Global.TiltTaylor

@[expose] public section

/-! Polynomial representation of a pair of exponential tests. The
displacement z factors from the numerator, so both endpoints admit
strict Bernstein certificates on the closed interval. -/
namespace Spencer.Global.Tilt.Check295
open Set Bivar
open Spencer.Global.Bent (Poly series)
open Spencer.Global.Bent.Poly
open Spencer.Global.Bent.Check320 (ps ev_ps)

def half : Poly := ⟨[1],2,by decide⟩
def sixth : Poly := ⟨[1],6,by decide⟩
def J (S : Poly) : Poly := S-(1-X)*S^2*half+(1-X)^2*S^3*sixth
def binary (S U Y : Poly) (m n : ℕ) : Poly :=
  let a := U*ps ((1-X)*U) m
  let b := 1+Y*ps Y n
  (a+K-J S*(1+(1-X)*a))*b - V*(1+(1-X)*a)

def plus (T C W : Poly) : Poly :=
  binary (W*H) T ((T+2*C)*(1+X)+4*lam*(1+X)^2) 5 11

def minus (T C W : Poly) : Poly :=
  binary (W*H) (T+2*C+4*lam*(1-X)) (T*(1+X)) 11 7

def valid (T C W : Poly) : Bool := (plus T C W).check && (minus T C W).check

theorem ev_half (x : ℝ) : half.atR x = 1/2 := by norm_num [half,atR,ueval]
theorem ev_sixth (x : ℝ) : sixth.atR x = 1/6 := by norm_num [sixth,atR,ueval]

set_option maxHeartbeats 900000 in
theorem binary_good {S U Y : Poly} {m n : ℕ} (hc : (binary S U Y m n).check = true)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    good (z x) (rule295.k x) (rule295.V x) (S.atR x) (U.atR x) (Y.atR x) m n := by
  have h := sound _ hc x hx.1 hx.2
  simp only [binary,J,ev_add,ev_sub,ev_mul,ev_ps,ev_pow,ev_nat,ev_X,ev_K,ev_V,ev_half,
    ev_sixth,Nat.cast_one] at h
  exact h

theorem valid_good {T C W : Poly} (hc : valid T C W = true)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    good (z x) (rule295.k x) (rule295.V x) (W.atR x*rule295.diag x) (T.atR x)
      ((T.atR x+2*C.atR x)*(1+x)+4*rule295.lam*(1+x)^2) 5 11 ∧
    good (z x) (rule295.k x) (rule295.V x) (W.atR x*rule295.diag x)
      (T.atR x+2*C.atR x+4*rule295.lam*z x) (T.atR x*(1+x)) 11 7 := by
  obtain ⟨hp,hm⟩ := Bool.and_eq_true_iff.mp hc
  have h1 := binary_good (S := W*H) (U := T) (Y := (T+2*C)*(1+X)+4*lam*(1+X)^2)
    (m := 5) (n := 11) hp hx
  have h2 := binary_good (S := W*H) (U := T+2*C+4*lam*(1-X)) (Y := T*(1+X))
    (m := 11) (n := 7) hm hx
  norm_num [ev_add,ev_sub,ev_mul,ev_pow,ev_nat,ev_X,ev_lam,ev_H] at h1 h2
  exact ⟨h1,h2⟩

end Spencer.Global.Tilt.Check295
