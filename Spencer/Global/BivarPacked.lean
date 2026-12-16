module

public import Spencer.Global.BivarBox

@[expose] public section

/-!
# Kronecker substitution for the univariate Bernstein check

Encode all coefficients by evaluating at a single large integer radix.
A bound for the sum of their absolute values rules out carries and
makes digit extraction a sound positivity test. The proof uses integer
arithmetic and works for any positive radix passing the size test.
-/
namespace Spencer.Global.Bivar.Packed

def encode (r : ℤ) : U → ℤ
  | [] => 0
  | a :: p => a + r * encode r p

def norm : U → ℤ
  | [] => 0
  | a :: p => |a| + norm p

theorem norm_nonneg (p : U) : 0 ≤ norm p := by
  induction p with
  | nil => simp [norm]
  | cons a p ih => exact add_nonneg (abs_nonneg a) ih

theorem encode_add (r : ℤ) (p q : U) :
    encode r (uadd p q) = encode r p + encode r q := by
  induction p generalizing q with
  | nil => simp [encode,uadd]
  | cons a p ih =>
    cases q <;> simp [encode,uadd,ih]
    ring

theorem norm_add (p q : U) : norm (uadd p q) ≤ norm p + norm q := by
  induction p generalizing q with
  | nil => simp [norm,uadd]
  | cons a p ih =>
    cases q with
    | nil => simp [norm,uadd]
    | cons b q =>
      rw [uadd,norm,norm,norm]
      linarith [abs_add_le a b,ih q]

theorem encode_scale (a r : ℤ) (p : U) :
    encode r (uscale a p) = a * encode r p := by
  induction p with
  | nil => simp [encode,uscale]
  | cons c p ih =>
    change a*c + r*encode r (uscale a p) = _
    rw [ih,encode]
    ring

theorem norm_scale (a : ℤ) (p : U) : norm (uscale a p) = |a| * norm p := by
  induction p with
  | nil => simp [norm,uscale]
  | cons c p ih =>
    change |a*c| + norm (uscale a p) = _
    rw [ih,norm,abs_mul,mul_add]

theorem encode_append (r : ℤ) (p : U) : encode r (p ++ [0]) = encode r p := by
  induction p <;> simp [encode, *]

theorem norm_append (p : U) : norm (p ++ [0]) = norm p := by
  induction p <;> simp [norm, *]

theorem encode_ulin (a b r : ℤ) (p : U) :
    encode r (ulin a b p) = (a+r*b)*encode r p := by
  rw [ulin,encode_add,encode,encode_scale,encode_scale,encode_append]
  ring

theorem norm_ulin (a b : ℤ) (p : U) : norm (ulin a b p) ≤ (|a|+|b|)*norm p := by
  unfold ulin
  apply (norm_add _ _).trans
  rw [norm,norm_scale,norm_scale,norm_append]
  simp [add_mul]

def transform (a b d r : ℤ) : U → ℤ × ℤ
  | [] => (0,1)
  | c :: p =>
    let v := transform a b d r p
    let w := (d+r*d)*v.2
    (c*w+(a+r*b)*v.1,w)

theorem transform_eq (a b d r : ℤ) (p : U) : transform a b d r p =
    (encode r (fastAux a b d p).1, encode r (fastAux a b d p).2) := by
  induction p with
  | nil => simp [transform,fastAux,encode]
  | cons c p ih =>
    simp only [transform,ih,fastAux,encode_add,encode_scale,encode_ulin]

def estimate (a b d : ℤ) : U → ℤ × ℤ
  | [] => (0,1)
  | c :: p =>
    let v := estimate a b d p
    let w := (|d|+|d|)*v.2
    (|c| * w+(|a|+|b|)*v.1,w)

theorem estimate_le (a b d : ℤ) (p : U) :
    norm (fastAux a b d p).1 ≤ (estimate a b d p).1 ∧
    norm (fastAux a b d p).2 ≤ (estimate a b d p).2 := by
  induction p with
  | nil => simp [estimate,fastAux,norm]
  | cons c p ih =>
    have h := (norm_ulin d d (fastAux a b d p).2).trans
      (mul_le_mul_of_nonneg_left ih.2 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    simp only [estimate,fastAux]
    refine ⟨(norm_add _ _).trans (add_le_add ?_ ?_),h⟩
    · rw [norm_scale]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    · exact (norm_ulin a b _).trans
        (mul_le_mul_of_nonneg_left ih.1 (add_nonneg (abs_nonneg _) (abs_nonneg _)))

def digits (r : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n+1, x =>
    let y := x % r
    decide (0 < y) && decide (2*y < r) && digits r n (x / r)

theorem digits_pos (r : ℤ) (p : U) (h : 2 * norm p < r)
    (ht : digits r p.length (encode r p) = true) :
    p.all (fun c => decide (0 < c)) = true := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [norm] at h
    have hl : 2 * norm p < r := by linarith [abs_nonneg c]
    have hc : 2 * |c| < r := by linarith [norm_nonneg p]
    have hr : 0 < r := by linarith [abs_nonneg c]
    simp only [List.length_cons,digits,encode,Int.add_mul_emod_self_left,
      Bool.and_eq_true,decide_eq_true_eq] at ht
    have nonneg : 0 ≤ c := by
      by_contra! hneg
      have hneg' : c % r = c+r := by
        have : (c+r) % r = c+r := Int.emod_eq_of_lt
          (by linarith [neg_le_abs c]) (by linarith)
        simpa using this
      linarith [neg_le_abs c,ht.1.2]
    have hcr : c < r := by linarith [le_abs_self c]
    rw [Int.emod_eq_of_lt nonneg hcr,Int.add_mul_ediv_left _ _ hr.ne',
      Int.ediv_eq_zero_of_lt nonneg hcr,zero_add] at ht
    simp [ht.1.1,ih hl ht.2]

def verify (a b d r : ℤ) (p : U) : Bool :=
  decide (2*(estimate a b d p).1 < r) &&
    digits r (p.length+1) (transform a b d r p).1

theorem verify_sound (a b d r : ℤ) (p : U) (h : verify a b d r p = true) :
    fast a b d p = true := by
  have hn : (fastAux a b d p).1.length = p.length + 1 := by
    simp [fastAux_eq,project,length_bern,liftX]
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,transform_eq] at h
  apply digits_pos r
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (estimate_le a b d p).1 (by norm_num)) h.1
  rw [hn]
  exact h.2

def grids (r : ℤ) (k n : ℕ) (p : B) : Bool :=
  p.all fun q => (List.range k).all fun i => verify i (i+1) k r (pad n q)

theorem grids_sound (r : ℤ) (k n : ℕ) (p : B) (h : grids r k n p = true) :
    p.all (fun q => grid k (pad n q)) = true := by
  refine List.all_eq_true.mpr fun q hq => List.all_eq_true.mpr fun i hi => ?_
  exact verify_sound _ _ _ r _ (List.all_eq_true.mp (List.all_eq_true.mp h q hq) i hi)

end Spencer.Global.Bivar.Packed
