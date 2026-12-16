module

public import Spencer.Global.R295.Profile
public import Spencer.Global.Jet
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# A polynomial coordinate budget for the global bound

Iqbal's scaling and Gu's profile (optimizationproblems PR 843, §1) motivate the polynomial.
Its needed differential inequality is checked on the whole closed interval
by a Bernstein identity. None of the approximations used to locate
the coefficients enters the proof.
-/

noncomputable section
namespace Spencer.Global.R295

namespace Coord

set_option maxHeartbeats 5000000

def p (y : ℝ) :=
  (29500000000 - 1958116997*y + 381393732*y^2 - 105767065*y^3 + 35057540*y^4 - 12858106*y^5 + 4874353*y^6 - 1700222*y^7 + 446199*y^8 - 60790*y^9) / 100000000000

def q (y : ℝ) :=
  (62916233994 - 28074128748*y + 14614823910*y^2 - 7886177880*y^3 + 4312408140*y^4 - 2340684588*y^5 + 1196572650*y^6 - 515141040*y^7 + 155138634*y^8 - 23100200*y^9) / 100000000000

def rho (x : ℝ) :=
  (29500000000 - 31458116997*x^2 + 2339510729*x^4 - 487160797*x^6 + 140824605*x^8 - 47915646*x^10 + 17732459*x^12 - 6574575*x^14 + 2146421*x^16 - 506989*x^18 + 60790*x^20) / 100000000000

def slope (x : ℝ) :=
  (-62916233994*x + 9358042916*x^3 - 2922964782*x^5 + 1126596840*x^7 - 479156460*x^9 + 212789508*x^11 - 92044050*x^13 + 34342736*x^15 - 9125802*x^17 + 1215800*x^19) / 100000000000

lemma factor (x : ℝ) : rho x = (1-x^2) * p (x^2) := by unfold rho p; ring

lemma lower (y : ℝ) (hy : 0 ≤ y) (hz : y ≤ 1) : 0.295 - 0.0197*y ≤ p y := by
  have hw : 0 ≤ 1-y := sub_nonneg.mpr hz
  have he : 100000000000 * (p y - (0.295 - 0.0197*y)) =
      11883003*y*(1-y)^8 +
      476457756*y^2*(1-y)^7 +
      2896713143*y^3*(1-y)^6 +
      8075171690*y^4*(1-y)^5 +
      12756514449*y^5*(1-y)^4 +
      12202904817*y^6*(1-y)^3 +
      7041836082*y^7*(1-y)^2 +
      2265741848*y^8*(1-y) +
      313268644*y^9 := by
    unfold p
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 100000000000)
  rw [he]
  positivity

lemma upper (y : ℝ) (hy : 0 ≤ y) (hz : y ≤ 1) : p y ≤ 0.295 := by
  have hw : 0 ≤ 1-y := sub_nonneg.mpr hz
  have he : 100000000000 * (0.295 - p y) =
      1958116997*y*(1-y)^8 +
      15283542244*y^2*(1-y)^7 +
      52263286857*y^3*(1-y)^6 +
      102244828310*y^4*(1-y)^5 +
      125143485551*y^5*(1-y)^4 +
      98117095183*y^6*(1-y)^3 +
      48118163918*y^7*(1-y)^2 +
      13494258152*y^8*(1-y) +
      1656731356*y^9 := by
    unfold p
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 100000000000)
  rw [he]
  positivity

/-- All Bernstein coefficients of the scaled curvature gap are positive. -/
lemma curvature (y : ℝ) (hy : 0 ≤ y) (hz : y ≤ 1) :
    2 * Round.gamma ≤ q y * (1 - (1-y)*p y) := by
  have hw : 0 ≤ 1-y := sub_nonneg.mpr hz
  have he : 10000000000000000000000 * (q y * (1 - (1-y)*p y) - 2 * Round.gamma) =
      36577000000000*(1-y)^19 +
      868222880596018*y*(1-y)^18 +
      2027799188076942*y^2*(1-y)^17 +
      46425619827986040*y^3*(1-y)^16 +
      245888031902591940*y^4*(1-y)^15 +
      444448353822860814*y^5*(1-y)^14 +
      297849147852485700*y^6*(1-y)^13 +
      708728291625690294*y^7*(1-y)^12 +
      3199650838012579674*y^8*(1-y)^11 +
      6065642806806770900*y^9*(1-y)^10 +
      5598097536738450812*y^10*(1-y)^9 +
      2420105866434988402*y^11*(1-y)^8 +
      433831229429314956*y^12*(1-y)^7 +
      432909494345485436*y^13*(1-y)^6 +
      562178856748352768*y^14*(1-y)^5 +
      259837383007736248*y^15*(1-y)^4 +
      39307584215151296*y^16*(1-y)^3 +
      809137045854368*y^17*(1-y)^2 +
      933370449806432*y^18*(1-y) +
      27200000000000*y^19 := by
    unfold p q Round.gamma
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 10000000000000000000000)
  rw [he]
  positivity

lemma monomial (x u : ℝ) (n : ℕ) :
    Jet (fun t => (x+t*u)^n) (n * x^(n-1) * u)
      (n * ((n-1:ℕ):ℝ) * x^(n-2) * u^2) := by
  have h := (Jet.affine x u).comp (Filter.Eventually.of_forall (hasDerivAt_pow n))
    ((hasDerivAt_pow (n-1) (x + 0*u)).const_mul (n:ℝ))
  simpa [Nat.sub_sub, mul_assoc] using h

set_option maxHeartbeats 5000000 in
lemma jet (x u : ℝ) : Jet (fun t => rho (x+t*u)) (slope x * u) (-q (x^2) * u^2) := by
  have h1 := (Jet.const 29500000000).sub ((monomial x u 2).const_mul 31458116997)
  have h2 := h1.add ((monomial x u 4).const_mul 2339510729)
  have h3 := h2.sub ((monomial x u 6).const_mul 487160797)
  have h4 := h3.add ((monomial x u 8).const_mul 140824605)
  have h5 := h4.sub ((monomial x u 10).const_mul 47915646)
  have h6 := h5.add ((monomial x u 12).const_mul 17732459)
  have h7 := h6.sub ((monomial x u 14).const_mul 6574575)
  have h8 := h7.add ((monomial x u 16).const_mul 2146421)
  have h9 := h8.sub ((monomial x u 18).const_mul 506989)
  have h10 := h9.add ((monomial x u 20).const_mul 60790)
  refine (h10.div_const 100000000000).congr ?_ ?_
  · unfold slope
    norm_num
    ring
  · unfold q
    norm_num
    ring

lemma sq_le (x : ℝ) (h : |x| ≤ 1) : x^2 ≤ 1 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg x) h 2).trans (by norm_num)

end Coord

open Coord

/-- A concrete polynomial profile, including its first and second variations. -/
def polyProfile : Profile where
  ρ := rho
  d := slope
  M := fun x => q (x^2)
  cont := by unfold rho; fun_prop
  zero := by norm_num [rho]
  endpts := by
    intro x hx
    rw [factor, ← sq_abs x, hx]
    norm_num
  bound := by
    intro x hx
    rw [factor]
    have hy := Coord.sq_le x hx
    exact (mul_le_mul_of_nonneg_left (upper _ (sq_nonneg x) hy) (sub_nonneg.mpr hy)).trans
      (by nlinarith [sq_nonneg x])
  lower := by
    intro x hx
    rw [factor]
    have hy := Coord.sq_le x hx
    exact mul_le_mul_of_nonneg_left (lower _ (sq_nonneg x) hy) (sub_nonneg.mpr hy)
  curv := by
    intro x hx
    rw [factor]
    exact curvature _ (sq_nonneg x) (Coord.sq_le x hx.le)
  jet := fun x _ u => jet x u

end Spencer.Global.R295
