module

public import Spencer.Global.BivarDirectDigits

@[expose] public section

/-!
# One-integer Bernstein certificates

Choose a radix strictly greater than twice the possible sum of absolute
coefficients. A single product-preserving evaluation encodes the full
rectangular table. We test its signs all at once after a constant bias.
-/
namespace Spencer.Global.Bivar.Packed
open Set

def quickWeight (w n : ℕ) : ℕ := ((2^(w+1))^n - 1) / (2^(w+1) - 1)

theorem quickWeight_eq (w n : ℕ) : quickWeight w n = weight w n := by
  have hk : 0 < 2^(w+1)-1 := by
    rw [pow_succ]
    have : 0 < 2^w := Nat.two_pow_pos _
    omega
  have he : (2^(w+1))^n = weight w n * (2^(w+1)-1) + 1 := by
    induction n with
    | zero => simp [weight]
    | succ n ih =>
      rw [weight,pow_succ',ih]
      generalize 2^(w+1) = k at *
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring
  rw [quickWeight,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ hk]

def quickMask (w n : ℕ) (x : ℤ) : Bool :=
  let bias := quickWeight w n
  let top := 2^w * bias
  decide (((x+↑((2^w-1)*bias)).toNat &&& top) = top)

theorem quickMask_eq (w n : ℕ) (x : ℤ) : quickMask w n x = mask w n x := by
  simp [quickMask,mask,quickWeight_eq]

namespace Circuit

def test (bits : ℕ) (a b d e f g : ℤ) (p : Circuit) : Bool :=
  let r : ℤ := ↑((2:ℕ)^(bits+1))
  let s := r^(p.m+1)
  decide (0 ≤ a ∧ a < b ∧ b ≤ d ∧ 0 ≤ e ∧ e < f ∧ f ≤ g) &&
  decide (2 * (p.bound * (d+d)^p.n * (g+g)^p.m) < r) &&
  quickMask bits ((p.m+1)*(p.n+1)) (p.run (a+s*b) (d+s*d) (e+r*f) (g+r*g))

theorem pad_length (p : Circuit) : (padB p.n p.poly).length = p.n := by
  have := p.height
  simp only [padB,List.length_append,List.length_replicate]
  omega

theorem full_encode (a b d e f g r : ℤ) (hd : 0 < d) (hg : 0 < g) (hr : 0 < r)
    (p : Circuit) :
    encode r (columns e f g p.m (bern a b d (padB p.n p.poly))) =
      p.run (a+r^(p.m+1)*b) (d+r^(p.m+1)*d) (e+r*f) (g+r*g) := by
  rw [encode_columns _ _ _ _ ((p.fits.padB _).bern p.wm _ _ _),← image_bern_as_fst]
  rw [fastHom,show (image (e+r*f) (g+r*g) p.m (padB p.n p.poly)).length = p.n by
    simp only [image,List.length_map,pad_length]]
  have hd' : 0 < d+r^(p.m+1)*d := by positivity
  have hg' : 0 < g+r*g := by positivity
  apply Int.cast_injective (α := ℝ)
  rw [homogeneous_eval _ _ _ _ hd' hg' _ _ _ p.pad_length.le (p.fits.padB _),
    eval_padB,p.spec _ _ _ _ hd' hg']
where
  image_bern_as_fst (x y : ℤ) (m : ℕ) (q : B) :
      (fastAux a b d (image x y m q)).1 = image x y m (bern a b d q) := by
    rw [image_bern]

theorem test_pos (bits : ℕ) (a b d e f g : ℤ) (p : Circuit)
    (hc : test bits a b d e f g p = true)
    (x z : ℝ) (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d))
    (hz : z ∈ Icc ((e:ℝ)/g) ((f:ℝ)/g)) :
    0 < eval p.poly x z := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,quickMask_eq] at hc
  obtain ⟨⟨⟨ha,hab,hbd,he,hef,hfg⟩,hb⟩,hm⟩ := hc
  have hd : 0 < d := by omega
  have hg : 0 < g := by omega
  have hx' : |a|+|b| ≤ |d|+|d| := by
    rw [abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ b by omega),abs_of_pos hd]; omega
  have hz' : |e|+|f| ≤ |g|+|g| := by
    rw [abs_of_nonneg he,abs_of_nonneg (show 0 ≤ f by omega),abs_of_pos hg]; omega
  have hf := (p.fits.padB p.n).bern p.wm a b d
  rw [← eval_padB p.n]
  apply positive_Icc a b d _ _ _ hab hd hx
  intro c hc
  rw [← eval_pad p.m]
  apply fast_pos _ _ _ _ _ hef hg hz
  apply columns_positive _ _ _ _ _ _ c hc
  apply mask_ok bits
  · have hi := (estimate_outer a b d (padB p.n p.poly)).1.trans
        (estimate_bound a b d _ hx').1
    rw [norm_map,total_padB,List.length_map,pad_length,abs_of_pos hd] at hi
    have h1 := (norm_columns e f g hz' hf).trans
      (mul_le_mul_of_nonneg_right hi (by positivity))
    rw [abs_of_pos hg] at h1
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.norm
      (pow_nonneg (show 0 ≤ d+d by omega) p.n)) (pow_nonneg (show 0 ≤ g+g by omega) p.m)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)) hb
  · rw [length_columns _ _ _ hf,length_bern,pad_length,full_encode _ _ _ _ _ _ _ hd hg (by positivity)]
    exact hm

end Circuit
end Spencer.Global.Bivar.Packed
