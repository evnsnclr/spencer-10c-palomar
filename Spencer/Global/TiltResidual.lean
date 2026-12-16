module

public import Spencer.Global.BentPoly
public import Spencer.Global.BentLog
public import Spencer.Global.TiltData

@[expose] public section

/-! The denominator-cleared entropy inequality. The proof checks a strict
degree-forty polynomial on the full unit interval. -/
noncomputable section
open Set
namespace Spencer.Global.Tilt
open Spencer.Global.Bent (Poly N E E_pos log_ratio)
namespace Rule

variable (P : Rule)

def gainDen (x : ℝ) := E (P.wt x true) (P.q x) * E (P.V x) (P.ell x)

def gainNum (x : ℝ) :=
  P.q x * (P.ell x-P.k x) * N (P.wt x true) (P.q x) * E (P.V x) (P.ell x) +
  P.ell x * (P.V x-P.ell x) * N (P.V x) (P.ell x) * E (P.wt x true) (P.q x)

def residual (x : ℝ) :=
  ((P.D+P.L)*(P.diag x)^2 - P.lam*(P.R*P.d x)^2) * P.gainDen x -
  P.R * P.diag x * ((4*P.lam*x^2*P.ell x*P.q x - P.B*P.alphaHi*P.d x) *
    P.gainDen x - P.gainNum x)

end Rule

namespace Check295
open Bivar Spencer.Global.Bent.Poly

def X : Poly := ⟨[0,1],1,by decide⟩
def K : Poly := ⟨[4020,-10439,15878,-6215],100000,by decide⟩
def V : Poly := ⟨[95951,82561,22469],100000,by decide⟩
def l : Poly := ⟨[50012,-47465,9764],100000,by decide⟩
def H : Poly := ⟨[2950,2950,-197,-197],10000,by decide⟩
def R : Poly := ⟨[165],100,by decide⟩
def dl : Poly := ⟨[1195],1000,by decide⟩
def lam : Poly := ⟨[219783705493],1625000000000,by decide⟩
def ml : Poly := ⟨[-107653852313],1000000000000,by decide⟩
def q : Poly := 1-(1-X)*l
def w : Poly := 1-(1-X)*K
def d : Poly := 1+2*X*l
def pn (a b : Poly) :=
  137*a^4 + 1762*a^3*b + 3762*a^2*b^2 + 1762*a*b^3 + 137*b^4
def pe (a b : Poly) :=
  30*(a+b)*(a^4 + 24*a^3*b + 76*a^2*b^2 + 24*a*b^3 + b^4)
def den := pe w q * pe V l
def num := q * (l-K) * pn w q * pe V l + l * (V-l) * pn V l * pe w q
def residual := (dl*H^2 - lam*(R*d)^2) * den -
  R*H*((4*lam*X^2*l*q - ml*d)*den - num)

set_option maxHeartbeats 8000000 in
theorem residual_check : residual.check = true := by decide +kernel

theorem ev_X (x : ℝ) : X.atR x = x := by simp [X,atR,ueval]
theorem ev_K (x : ℝ) : K.atR x = rule295.k x := by norm_num [K,atR,ueval,rule295]; ring
theorem ev_V (x : ℝ) : V.atR x = rule295.V x := by norm_num [V,atR,ueval,rule295]; ring
theorem ev_l (x : ℝ) : l.atR x = rule295.ell x := by norm_num [l,atR,ueval,rule295]; ring
theorem ev_H (x : ℝ) : H.atR x = rule295.diag x := by
  norm_num [H,atR,ueval,Rule.diag,rule295]; ring
theorem ev_R (x : ℝ) : R.atR x = rule295.R := by norm_num [R,atR,ueval,Rule.R,rule295]
theorem ev_dl (x : ℝ) : dl.atR x = rule295.D + rule295.L := by norm_num [dl,atR,ueval,rule295]
theorem ev_lam (x : ℝ) : lam.atR x = rule295.lam := by norm_num [lam,atR,ueval,Rule.lam,rule295]
theorem ev_ml (x : ℝ) : ml.atR x = rule295.B * rule295.alphaHi := by norm_num [ml,atR,ueval,rule295]

theorem ev_pn (a b : Poly) (x : ℝ) : (pn a b).atR x = N (a.atR x) (b.atR x) := by
  norm_num [pn,N,ev_add,ev_mul,ev_pow,ev_nat]
theorem ev_pe (a b : Poly) (x : ℝ) : (pe a b).atR x = E (a.atR x) (b.atR x) := by
  norm_num [pe,E,ev_add,ev_mul,ev_pow,ev_nat]

theorem ev_q (x : ℝ) : q.atR x = rule295.q x := by
  norm_num [q,ev_sub,ev_mul,ev_nat,ev_X,ev_l,Rule.q,Rule.p,z]
theorem ev_w (x : ℝ) : w.atR x = rule295.wt x true := by
  norm_num [w,ev_sub,ev_mul,ev_nat,ev_X,ev_K,Rule.wt,z]
theorem ev_d (x : ℝ) : d.atR x = rule295.d x := by
  norm_num [d,ev_add,ev_mul,ev_nat,ev_X,ev_l,Rule.d]

theorem ev_den (x : ℝ) : den.atR x = rule295.gainDen x := by
  simp only [den,ev_mul,ev_pe,ev_w,ev_q,ev_V,ev_l,Rule.gainDen]

theorem ev_num (x : ℝ) : num.atR x = rule295.gainNum x := by
  simp only [num,ev_add,ev_mul,ev_sub,ev_pe,ev_pn,ev_w,ev_q,ev_V,ev_l,ev_K,Rule.gainNum]

theorem residual_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < rule295.residual x := by
  have h := sound _ residual_check x hx.1 hx.2
  norm_num [residual,ev_mul,ev_sub,ev_pow,ev_dl,ev_H,ev_lam,ev_R,ev_d,ev_den,ev_num,
    ev_q,ev_nat,ev_ml,ev_X,ev_l] at h
  exact sub_pos.mpr h

theorem signs {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 < rule295.ell x ∧ rule295.k x < rule295.ell x ∧ rule295.ell x < rule295.V x ∧
    0 < rule295.q x ∧ 0 < rule295.diag x ∧ 0 < 1 - z x * rule295.V x := by
  have hl := sound l (by decide +kernel) x hx.1 hx.2
  have hk := sound (l-K) (by decide +kernel) x hx.1 hx.2
  have hv := sound (V-l) (by decide +kernel) x hx.1 hx.2
  have hq := sound q (by decide +kernel) x hx.1 hx.2
  have hh := sound H (by decide +kernel) x hx.1 hx.2
  have hw := sound (1-(1-X)*V) (by decide +kernel) x hx.1 hx.2
  simp only [ev_sub,ev_l,ev_K,ev_V,ev_q,ev_H,sub_pos] at hl hk hv hq hh
  norm_num [ev_sub,ev_mul,ev_nat,ev_X,ev_V] at hw
  exact ⟨hl,hk,hv,hq,hh,sub_pos.mpr hw⟩

end Check295
end Spencer.Global.Tilt
