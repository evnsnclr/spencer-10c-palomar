module

public import Spencer.Global.BentResidual

@[expose] public section

/-! Endpoint exclusion polynomials. The minus-endpoint bound vanishes
at x=1. We check strict positivity after factoring out 1-x. -/
noncomputable section
open Set
namespace Spencer.Global.Bent

def series (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => series t n + t^n / (n+1).factorial

theorem series_lower (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    1+t*series t n ≤ Real.exp t := by
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg ht (n+1))
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,series,pow_succ]
    ring

namespace Check320
open Bivar Poly

def invFact (n : ℕ) : Poly :=
  ⟨[1],n.factorial,by exact_mod_cast Nat.factorial_pos n⟩

def ps (t : Poly) : ℕ → Poly
  | 0 => 0
  | n+1 => ps t n + t^n * invFact (n+1)

theorem ev_invFact (x : ℝ) (n : ℕ) : (invFact n).atR x = 1 / n.factorial := by
  simp [invFact,atR,ueval]

theorem ev_ps (t : Poly) (n : ℕ) (x : ℝ) : (ps t n).atR x = series (t.atR x) n := by
  induction n with
  | zero => norm_num [ps,series,ev_nat]
  | succ n ih => rw [ps,ev_add,ev_mul,ev_pow,ev_invFact,ih,series,mul_one_div]

def k0 : Poly := ⟨[92311648439],125000000000,by decide⟩
def kc : Poly := ⟨[28535744249],25000000000,by decide⟩
def w0 : Poly := ⟨[92],825,by decide⟩

def yp (u : Poly) := 2*u*(1+X)+4*lam*(1+X)^2
def ym (u : Poly) := 2*u+4*lam*(1-X)
def plus (u a : Poly) :=
  (K+a*H)*(1+yp u * ps (yp u) 10)-V
def minus (u a : Poly) :=
  (1-(1-X)*V+(1-X)*(a*H)) * ym u * ps ((1-X)*ym u) 8 + (K+a*H-V)

set_option maxHeartbeats 8000000
theorem l_plus : (plus k0 w0).check = true := by decide +kernel
theorem h_plus : (plus kc 0).check = true := by decide +kernel
theorem l_minus : (minus k0 w0).check = true := by decide +kernel
theorem h_minus : (minus kc 0).check = true := by decide +kernel

theorem ev_k0 (x : ℝ) : k0.atR x = rule320.kappa rule320.t₀ := by
  norm_num [k0,atR,ueval,Rule.kappa,rule320]
theorem ev_kc (x : ℝ) : kc.atR x = rule320.kappa rule320.tc := by
  norm_num [kc,atR,ueval,Rule.kappa,rule320]
theorem ev_w0 (x : ℝ) : w0.atR x = rule320.W / rule320.R := by
  norm_num [w0,atR,ueval,Rule.R,rule320]

theorem lower (u a : Poly) (hc : (plus u a).check = true)
    (hd : (minus u a).check = true) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let S := a.atR x * rule320.diag x
    let t := 2*u.atR x*(1+x)+4*rule320.lam*(1+x)^2
    let g := 2*u.atR x+4*rule320.lam*(1-x)
    rule320.V x < (rule320.k x+S)*(1+t*series t 10) ∧
    0 < (1-(1-x)*rule320.V x+(1-x)*S) * g * series ((1-x)*g) 8 + (rule320.k x+S-rule320.V x) := by
  have h1 := sound _ hc x hx.1 hx.2
  have h2 := sound _ hd x hx.1 hx.2
  norm_num [plus,minus,yp,ym,ev_mul,ev_add,ev_pow,ev_sub,ev_nat,ev_ps,ev_K,ev_H,ev_lam,ev_X,ev_V] at h1 h2
  exact ⟨h1,h2⟩

end Check320
end Spencer.Global.Bent
