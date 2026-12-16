module

public import Spencer.Global.TiltData
public import Spencer.Global.TiltExcludedKernel

@[expose] public section

/-!
# Excluded mass under exponential tilting

Move a linear term from the slack exponent to the full displacement.
The remaining decay is convex, so the two branch sums follow from the
certified endpoint inequalities. The unused budget pays for the tilt.
-/
noncomputable section
open Set
namespace Spencer.Global.Tilt.Rule
open Round (dist sign)
open Round.Excluded (slack slack_eq slack_nonneg)
variable {n : ℕ} (P : Rule) (h : Scalar P)

def gainAt (T t x a : ℝ) (b : Bool) :=
  P.wt x b * Real.exp (-T*|sign b - x|) * P.tDecay T t (slack x a b)

include h

theorem mass_nonneg (x : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ε : Fin n → Bool) : 0 ≤ P.mass x ε :=
  mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun j _ ↦ h.wt_nonneg (hx j) (ε j))

lemma gainAt_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (T t a : ℝ) (b : Bool) :
    0 ≤ P.gainAt T t x a b :=
  mul_nonneg (mul_nonneg (h.wt_nonneg hx b) (Real.exp_pos _).le) (Real.exp_pos _).le

lemma sum_gainAt_le {T t x a M : ℝ}
    (hk : 0 < P.kappa t - T) (hs : 2*P.lam ≤ (P.kappa t-T)^2)
    (hx : x ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 1)
    (he : P.tFactor T t x 1 ≤ M ∧ P.tFactor T t x (-1) ≤ M) :
    ∑ b, P.gainAt T t x a b ≤ M := by
  rw [Fintype.sum_bool]
  simp only [gainAt, slack, sign, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
    sub_neg_eq_add]
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonpos (show -1-x ≤ 0 by linarith [hx.1]),
    show -(-1-x) = 1+x by ring]
  exact kernel_endpoints hk h.lam_pos hs hx ha
    (mul_nonneg (h.wt_nonneg hx true) (Real.exp_pos (-T*(1-x))).le)
    (mul_nonneg (h.wt_nonneg hx false) (Real.exp_pos (-T*(1+x))).le) he

lemma margin_slope {u : ℝ} (hk : 0 < P.kappa (P.alpha*u)) :
    P.kappa (P.alpha*u) ≤ 2 * P.lam * u - P.mu := by
  have hv : 0 < 2 * P.A * (P.alpha * u) - P.B :=
    pos_of_mul_pos_right hk h.alphaLo_pos.le
  apply (mul_le_mul_of_nonneg_right h.alphaLo_le hv.le).trans
  have hh : P.alpha^2 = P.gamma/P.a := Real.sq_sqrt (div_pos h.gamma_pos h.a_pos).le
  rw [lam, mu, ← hh]
  exact (by ring : P.alpha * (2*P.A*(P.alpha*u)-P.B) =
    2*(P.A*P.alpha^2)*u-P.B*P.alpha).le

lemma decay_sum_le {T u d : ℝ} (hT : 0 ≤ T) (hk : 0 < P.kappa (P.alpha*u) - T)
    (s : Fin n → ℝ) (h0 : ∀ j, 0 ≤ s j) (hs : ∑ j, s j ≤ d-u) :
    Real.exp (-P.f d) ≤ Real.exp (-P.f u+T*u) * Real.exp (-T*d) *
      ∏ j, P.tDecay T (P.alpha * u) (s j) := by
  have hd : 0 ≤ d-u := le_trans (Finset.sum_nonneg fun j _ ↦ h0 j) hs
  have hs2 : ∑ j, s j ^ 2 ≤ (d-u)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ h0 j).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ h0 j) hs 2)
  have h1 := mul_le_mul_of_nonneg_left hs2 h.lam_pos.le
  have h2 := mul_le_mul_of_nonneg_right
    (P.margin_slope h (u := u) (hT.trans_lt (sub_pos.mp hk))) hd
  have h3 := mul_le_mul_of_nonneg_left hs hk.le
  unfold tDecay
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  unfold f
  linarith only [h1,h2,h3]

lemma violation_le (x a : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ha : ∀ j, |a j| ≤ 1) (T u : ℝ) (hT : 0 ≤ T) (hk : 0 < P.kappa (P.alpha*u) - T)
    (ε : Fin n → Bool) (hv : u < ∑ j, a j * (sign (ε j) - x j)) :
    P.mass x ε ≤ Real.exp (-P.f u+T*u) * ∏ j, P.gainAt T (P.alpha*u) (x j) (a j) (ε j) := by
  let s : Fin n → ℝ := fun j ↦ slack (x j) (a j) (ε j)
  have h0 : ∀ j, 0 ≤ s j := fun j ↦ slack_nonneg (x j) (ha j) (ε j)
  have hs : ∑ j, s j ≤ dist x ε - u := by
    calc
      ∑ j, s j = ∑ j, (|sign (ε j) - x j| - a j * (sign (ε j) - x j)) :=
        Finset.sum_congr rfl fun j _ ↦ slack_eq (hx j) (a j) (ε j)
      _ ≤ dist x ε - u := by
        rw [Finset.sum_sub_distrib]
        exact sub_le_sub_left hv.le _
  have hw : 0 ≤ ∏ j, P.wt (x j) (ε j) := Finset.prod_nonneg fun j _ ↦ h.wt_nonneg (hx j) (ε j)
  refine (mul_le_mul_of_nonneg_right (P.decay_sum_le h hT hk s h0 hs) hw).trans ?_
  unfold gainAt Round.dist
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  dsimp [s]
  exact le_of_eq (by ring)

/-- The excluded mass is bounded by the quadratic price times a factor
that compensates for the unused fraction of the budget. -/
theorem excluded_weight (x a : Fin n → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (ha : ∀ j, |a j| ≤ 1) (hb : (∑ j, P.budget (x j)) ≤ P.R)
    (u : ℝ) (hu : P.t₀ ≤ P.alpha * u) :
    (∑ ε : Fin n → Bool, if u < ∑ j, a j * (sign (ε j) - x j) then P.mass x ε else 0)
      ≤ Real.exp (-P.Q (P.alpha * u) + (P.D + P.L) * (1 - (∑ j, P.budget (x j)) / P.R)) := by
  let t := P.alpha * u
  obtain ⟨T,hT,hk,hsq,hcost,he⟩ := h.tilted t hu
  let c := T*t/P.alphaLo
  let B := ∑ j, P.budget (x j)
  let g : Fin n → Bool → ℝ := fun j b ↦ P.gainAt T t (x j) (a j) b
  have hg : ∀ j b, 0 ≤ g j b := fun j ↦ P.gainAt_nonneg h (hx j) T t (a j)
  have hs : ∑ ε : Fin n → Bool, ∏ j, g j (ε j) ≤ Real.exp (-c * B / P.R) := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n ↦ Bool) g]
    refine (Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun b _ ↦ hg j b)
      (fun j _ ↦ P.sum_gainAt_le h hk hsq (hx j) (ha j) (he (x j) (hx j)))).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact le_rfl
  have hu0 : 0 < u := pos_of_mul_pos_right (h.t₀_pos.trans_le hu) h.alpha_pos.le
  have htu : T*u ≤ c := by
    apply (le_div_iff₀ h.alphaLo_pos).mpr
    rw [mul_assoc, mul_comm u]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.alphaLo_le hu0.le) hT
  have hleft : 0 ≤ 1 - B / P.R := sub_nonneg.mpr
    ((div_le_iff₀ h.R_pos).mpr (by simpa [B] using hb))
  have hc : c * (1 - B / P.R) ≤ (P.D+P.L) * (1 - B / P.R) :=
    mul_le_mul_of_nonneg_right hcost hleft
  calc
    _ ≤ ∑ ε : Fin n → Bool, Real.exp (-P.f u+T*u) * ∏ j, g j (ε j) := by
      refine Finset.sum_le_sum ?_
      intro ε _
      split
      · exact P.violation_le h x a hx ha T u hT hk ε (by assumption)
      · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ ↦ hg j (ε j))
    _ ≤ Real.exp (-P.f u+T*u) * Real.exp (-c * B / P.R) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, P.Q_scaled h]
      change -P.f u+T*u + -c*B/P.R ≤ -P.f u + (P.D+P.L)*(1-B/P.R)
      simp only [div_eq_mul_inv] at hc ⊢
      linarith only [htu,hc]

end Spencer.Global.Tilt.Rule
