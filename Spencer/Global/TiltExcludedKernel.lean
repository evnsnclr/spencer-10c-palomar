module

public import Spencer.Global.Excluded

@[expose] public section

/-!
# Convex decay for the tilted product estimate

All parameters are explicit. The coefficient of either branch may vanish.
-/
noncomputable section
open Set
namespace Spencer.Global.Tilt

def kernel (K L s : ℝ) := Real.exp (-K*s - L*s^2)

lemma kernel_convex {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (h2 : 2*L ≤ K^2) : ConvexOn ℝ (Ici 0) (kernel K L) := by
  let D : ℝ → ℝ := fun s ↦ kernel K L s * (-K - 2 * L * s)
  let DD : ℝ → ℝ := fun s ↦ kernel K L s * ((K + 2 * L * s)^2 - 2 * L)
  have hd (s : ℝ) : HasDerivAt (kernel K L) (D s) s := by
    have hi := hasDerivAt_id' s
    convert ((hi.const_mul (-K)).sub ((hi.pow 2).const_mul L)).exp using 1
    all_goals try rfl
    dsimp [D, kernel]
    ring
  have hdd (s : ℝ) : HasDerivAt D (DD s) s := by
    have hi := hasDerivAt_id' s
    convert (hd s).mul ((hi.const_mul (2 * L)).const_sub (-K)) using 1
    all_goals try rfl
    dsimp [D, DD]
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := D) (f'' := DD) (convex_Ici 0)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s _ ↦ (hdd s).hasDerivWithinAt) ?_
  intro s hs
  have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
  refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h2.trans ?_))
  apply pow_le_pow_left₀ hK.le _ 2
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos (by norm_num) hL).le hs0)

lemma kernel_endpoints {K L p m x b M : ℝ} (hK : 0 < K) (hL : 0 < L) (h2 : 2*L ≤ K^2)
    (hx : x ∈ Icc (0:ℝ) 1) (hb : |b| ≤ 1) (hp0 : 0 ≤ p) (hm0 : 0 ≤ m)
    (he : p * kernel K L ((1-1)*(1-x)) + m * kernel K L ((1+1)*(1+x)) ≤ M ∧
      p * kernel K L ((1-(-1))*(1-x)) + m * kernel K L ((1+(-1))*(1+x)) ≤ M) :
    p * kernel K L ((1-b)*(1-x)) + m * kernel K L ((1+b)*(1+x)) ≤ M := by
  let c := (1-b)/2
  let d := (1+b)/2
  have hc : 0 ≤ c := by dsimp [c]; linarith [(abs_le.mp hb).2]
  have hd : 0 ≤ d := by dsimp [d]; linarith [(abs_le.mp hb).1]
  have hcd : c+d = 1 := by unfold c d; ring
  have hp := (kernel_convex hK hL h2).2
    (mem_Ici.mpr (show 0 ≤ 2*(1-x) by linarith [hx.2]))
    (mem_Ici.mpr (le_refl (0:ℝ))) hc hd hcd
  have hm := (kernel_convex hK hL h2).2
    (mem_Ici.mpr (le_refl (0:ℝ)))
    (mem_Ici.mpr (show 0 ≤ 2*(1+x) by linarith [hx.1])) hc hd hcd
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hp hm
  rw [show c * (2*(1-x)) = (1-b)*(1-x) by unfold c; ring] at hp
  rw [show d * (2*(1+x)) = (1+b)*(1+x) by unfold d; ring] at hm
  have he1 := mul_le_mul_of_nonneg_left he.1 hd
  have he2 := mul_le_mul_of_nonneg_left he.2 hc
  simp only [sub_self, zero_mul, add_neg_cancel, sub_neg_eq_add,
    show (1:ℝ)+1=2 by norm_num] at he1 he2
  linarith only [mul_le_mul_of_nonneg_left hp hp0,
    mul_le_mul_of_nonneg_left hm hm0, he1, he2,
    congrArg (fun r ↦ r*M) hcd]

end Spencer.Global.Tilt
