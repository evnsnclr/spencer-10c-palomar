module

public import Spencer.Global.BivarPackedTensor

@[expose] public section

/-!
# Simultaneous sign test for homogeneous coefficients

For radix R = 2^(w+1) the certified bound gives |c| < R/2 for every
coefficient. Adding R/2 - 1 to every digit causes no carry, and the high
bit of the shifted digit is set exactly when c is strictly positive. A
single mask therefore tests all signs in each packed row.
-/
namespace Spencer.Global.Bivar.Packed

def weight (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 2^(w+1) * weight w n

def mask (w n : ℕ) (x : ℤ) : Bool :=
  let top := 2^w * weight w n
  decide (((x+↑((2^w-1)*weight w n)).toNat &&& top) = top)

def maskedCore (a b d : ℤ) (w m k : ℕ) (p : B) : Bool :=
  let r : ℤ := ↑((2:ℕ)^(w+1))
  let n := max m (width p)
  decide (2 * ((estimate a b d (p.map norm)).1 * (|↑k|+|↑k|)^n) < r) &&
    (List.range k).all fun i =>
      (fastAux a b d (image (i+r*(i+1)) (k+r*k) n p)).1.all (mask w (n+1))

theorem shift_mask (w a x y : ℕ) (ha : a < 2^(w+1))
    (h : (a + 2^(w+1)*x) &&& (2^w+2^(w+1)*y) = (2^w+2^(w+1)*y)) :
    2^w ≤ a ∧ x &&& y = y := by
  have h2 : 2^w < 2^(w+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos w
    omega
  constructor
  · have h0 := congrArg (fun z : ℕ => z % 2^(w+1)) h
    simp only [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt h2] at h0
    rw [← h0]
    exact Nat.and_le_left
  · have h0 := congrArg (fun z : ℕ => z >>> (w+1)) h
    simp only [Nat.shiftRight_and_distrib] at h0
    simp only [Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt ha,Nat.div_eq_of_lt h2,
      zero_add] at h0
    exact h0

def bias (w : ℕ) (p : U) : ℤ :=
  encode (↑((2:ℕ)^(w+1))) p + ↑((2^w-1)*weight w p.length)

theorem bias_cons (w : ℕ) (c : ℤ) (p : U) : bias w (c::p) =
    c + (↑((2:ℕ)^w)-1) + ↑((2:ℕ)^(w+1))*bias w p := by
  rw [bias,bias,encode,List.length_cons,weight]
  simp only [Int.natCast_mul,Int.natCast_sub (Nat.two_pow_pos w)]
  push_cast
  ring

theorem bias_bounds (w : ℕ) (p : U) (h : 2*norm p < ↑((2:ℕ)^(w+1))) :
    0 ≤ bias w p ∧
      (mask w p.length (encode (↑((2:ℕ)^(w+1))) p) = true →
       p.all (fun c => decide (0 < c)) = true) := by
  induction p with
  | nil => simp [bias,weight,encode]
  | cons c p ih =>
    rw [norm] at h
    obtain ⟨hn,hi⟩ := ih (by linarith [abs_nonneg c])
    let a := c + (↑((2:ℕ)^w) - 1 : ℤ)
    let r := (↑((2:ℕ)^(w+1)) : ℤ)
    have dr : r = 2 * ↑((2:ℕ)^w) := by simp [r,pow_succ']
    change 2 * (|c| + norm p) < r at h
    have hnp := norm_nonneg p
    have hp0 := neg_le_abs c
    have hp1 := le_abs_self c
    have ha : 0 ≤ a := by unfold a; linarith
    have har : a < r := by unfold a; linarith
    have hr : 0 ≤ r := by omega
    constructor
    · rw [bias_cons]
      exact add_nonneg ha (mul_nonneg hr hn)
    · intro hs
      change decide ((bias w (c::p)).toNat &&& (2^w*weight w (c::p).length) =
        2^w*weight w (c::p).length) = true at hs
      replace hs := of_decide_eq_true hs
      rw [bias_cons,Int.toNat_add ha (mul_nonneg hr hn),
        Int.toNat_mul hr hn, List.length_cons,weight] at hs
      have e : r.toNat = 2^(w+1) := by unfold r; rw [Int.toNat_natCast]
      have eh : 2^w*(1+2^(w+1)*weight w p.length) =
          2^w+2^(w+1)*(2^w*weight w p.length) := by ring
      rw [e,eh] at hs
      have hj := shift_mask w a.toNat _ _ (by unfold r at har; omega) hs
      have hp : 0 < c := by
        have h0 := hj.1
        unfold a at h0
        omega
      have hp' := hi (by rw [mask,decide_eq_true_eq]; exact hj.2)
      simp [hp,hp']

theorem mask_ok (w : ℕ) (p : U) (h : 2*norm p < ↑((2:ℕ)^(w+1)))
    (hm : mask w p.length (encode (↑((2:ℕ)^(w+1))) p) = true) :
    p.all (fun c => decide (0 < c)) = true := (bias_bounds w p h).2 hm

theorem maskedCore_sound (a b d : ℤ) (w m k : ℕ) (p : B)
    (hc : maskedCore a b d w m k p = true) :
    (bern a b d p).all (fun q => grid k (pad m q)) = true := by
  let r : ℤ := ↑((2:ℕ)^(w+1))
  let n := max m (width p)
  simp only [maskedCore,Bool.and_eq_true,decide_eq_true_eq] at hc
  refine List.all_eq_true.mpr fun q hq => List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  have he : (pad m q).length = n := by
    have h := size_bern a b d p q hq
    simp only [pad,List.length_append,List.length_replicate,n]
    omega
  have hpad : pad m q = pad n q := by
    have h := size_bern a b d p q hq
    unfold pad n
    rw [show max m (width p) - q.length = m - q.length by omega]
  have hab : |(i:ℤ)| + |(i:ℤ)+1| ≤ |(k:ℤ)| + |(k:ℤ)| := by
    rw [abs_of_nonneg (show 0 ≤ (i:ℤ)+1 by omega)]
    simp only [Int.natCast_nonneg,abs_of_nonneg]
    omega
  apply mask_ok w
  · have hn := (estimate_le i (i+1) k (pad m q)).1.trans
      (estimate_bound _ _ _ _ hab).1
    rw [norm_pad,he] at hn
    have h0 := mul_le_mul_of_nonneg_right
      ((norm_le_total hq).trans (estimate_outer a b d p).1)
      (pow_nonneg (add_nonneg (abs_nonneg (k:ℤ)) (abs_nonneg (k:ℤ))) n)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hn.trans h0) (by norm_num)) hc.1
  · have h := List.all_eq_true.mp hc.2 i hi
    rw [image_bern] at h
    have hj := List.all_eq_true.mp h _ (List.mem_map_of_mem hq)
    have hl : (fastAux i (i+1) k (pad m q)).1.length = n + 1 := by
      simp [fastAux_eq,project,length_bern,liftX,he]
    have hv := congrArg Prod.fst
      ((transform_eq i (i+1) k r (pad m q)).symm.trans
        (hom_transform i (i+1) k r (pad m q)))
    simp only [he] at hv
    rw [hpad,hom_pad] at hv
    rw [hl,hpad,hv]
    exact hj

def masked (w m n k : ℕ) (a b d : ℤ) (p : B) : Bool :=
  maskedCore a b d w m k (padB n (swap p))

theorem masked_sound (w m n k : ℕ) (a b d : ℤ) (p : B)
    (hc : masked w m n k a b d p = true) : box m n k a b d p = true :=
  maskedCore_sound a b d w m k _ hc

end Spencer.Global.Bivar.Packed
