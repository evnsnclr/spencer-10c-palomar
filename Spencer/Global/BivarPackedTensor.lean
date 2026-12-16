module

public import Spencer.Global.BivarPackedOuter

@[expose] public section

/-!
# Fusing the two Bernstein transforms

A row of degree at most m has a homogeneous evaluation linear in the input
coefficients. Evaluating it at a sufficiently large radix therefore commutes
with the other Bernstein transform. This removes an entire table of
intermediate certificates. The absolute coefficient estimate below bounds
all digits before we read out the signs.
-/
namespace Spencer.Global.Bivar.Packed

def hom (x y : ℤ) : ℕ → U → ℤ
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, a :: p => a * y^(n+1) + x * hom x y n p

theorem hom_nil (x y : ℤ) (m : ℕ) : hom x y m [] = 0 := by cases m <;> rfl

theorem hom_add (x y : ℤ) (m : ℕ) (p q : U) :
    hom x y m (uadd p q) = hom x y m p + hom x y m q := by
  induction m generalizing p q with
  | zero => simp [hom]
  | succ n ih => cases p <;> cases q <;> simp [hom,uadd,ih]; ring

theorem hom_scale (x y : ℤ) (m : ℕ) (a : ℤ) (p : U) :
    hom x y m (uscale a p) = a * hom x y m p := by
  induction m generalizing p with
  | zero => simp [hom]
  | succ n ih =>
    cases p with
    | nil => simp [uscale,hom]
    | cons c p =>
      change hom x y _ (a*c :: uscale a p) = _
      rw [hom,hom,ih]
      ring

theorem hom_transform (a b d r : ℤ) (q : U) :
    transform a b d r q =
      (hom (a+r*b) (d+r*d) q.length q, (d+r*d)^q.length) := by
  induction q with
  | nil => simp [hom,transform]
  | cons c q ih => rw [transform,ih,List.length_cons,hom,pow_succ']

theorem hom_pad (x y : ℤ) (n : ℕ) (p : U) :
    hom x y n (pad n p) = hom x y n p := by
  unfold pad
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil =>
      have h := ih []
      simp only [List.nil_append,List.length_nil,Nat.sub_zero,hom_nil] at h
      simp [List.replicate_succ,hom,h]
    | cons c p =>
      simp only [List.length_cons,Nat.succ_sub_succ_eq_sub,List.cons_append,hom,ih]

def image (x y : ℤ) (m : ℕ) (p : B) : U := p.map (hom x y m)

theorem image_add (x y : ℤ) (m : ℕ) (p q : B) :
    image x y m (add p q) = uadd (image x y m p) (image x y m q) := by
  induction p generalizing q with
  | nil => rfl
  | cons c p ih =>
    cases q with
    | nil => rfl
    | cons e q =>
      change hom x y m (uadd c e) :: image x y m (add p q) = _ :: _
      rw [hom_add,ih]; rfl

theorem image_scale (a x y : ℤ) (m : ℕ) (p : B) :
    image x y m (scale a p) = uscale a (image x y m p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change hom x y m (uscale a c) :: image x y m (scale a p) = _ :: _
    rw [hom_scale,ih]; rfl

theorem image_lin (a b x y : ℤ) (m : ℕ) (p : B) :
    image x y m (lin a b p) = ulin a b (image x y m p) := by
  rw [lin,image_add,image_scale]
  change uadd _ (hom x y m [] :: image x y m (scale b p)) = _
  rw [image_scale]
  simp [image,ulin,hom_nil]

theorem image_times {p : B} (x y : ℤ) (m : ℕ) (hp : Sized 1 p) (u : U) :
    image x y m (times p u) = uscale (hom x y m u) (pack 0 p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hp c (by simp))
    change hom x y m (umul [a] u) :: image x y m (times p u) = _ :: _
    rw [times_aux,hom_add,hom_scale,ih (fun z hz => hp z (by simp [hz]))]
    have h0 : hom x y m [0] = 0 := by cases m <;> simp [hom,hom_nil]
    simp [h0,encode,mul_comm,uscale,pack]

theorem image_bern (a b d x y : ℤ) (m : ℕ) (p : B) :
    fastAux a b d (image x y m p) =
      (image x y m (bern a b d p),pack 0 (denpow d p.length)) := by
  induction p with
  | nil => simp [fastAux,image,pack,bern,denpow,hom_nil,encode]
  | cons c p ih =>
    change fastAux a b d (hom x y m c :: image x y m p) = _
    rw [fastAux,ih,bern,image_add,image_times _ _ _ (size_denpow d _),image_lin]
    simp only [List.length_cons,denpow,pack_lin]

theorem norm_pad (m : ℕ) (q : U) : norm (pad m q) = norm q := by
  suffices ∀ n, norm (q ++ List.replicate n 0) = norm q by exact this _
  intro n
  induction q with
  | nil => induction n <;> simp_all [List.replicate_succ,norm]
  | cons c q ih => simp [norm,ih]

theorem estimate_bound (a b d : ℤ) (q : U) (hab : |a| + |b| ≤ |d| + |d|) :
    (estimate a b d q).1 ≤ norm q * (|d| + |d|)^q.length ∧
    (estimate a b d q).2 = (|d| + |d|)^q.length := by
  induction q with
  | nil => simp [estimate,norm]
  | cons c q ih =>
    simp only [estimate,norm,List.length_cons,ih.2,pow_succ',and_true]
    rw [add_mul |c|]
    refine add_le_add le_rfl ?_
    have h := mul_le_mul_of_nonneg_left ih.1 (add_nonneg (abs_nonneg a) (abs_nonneg b))
    refine h.trans ((mul_le_mul_of_nonneg_right hab ?_).trans (le_of_eq ?_))
    · exact mul_nonneg (norm_nonneg _) (pow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
    · ring

theorem norm_le_total {q : U} {p : B} (h : q ∈ p) : norm q ≤ total p := by
  induction p with
  | nil => simp at h
  | cons c p ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_add_of_nonneg_right (total_nonneg p)
    · exact (ih h).trans (le_add_of_nonneg_left (norm_nonneg _))

def tensorCore (a b d r : ℤ) (m k : ℕ) (p : B) : Bool :=
  let n := max m (width p)
  decide (2 * ((estimate a b d (p.map norm)).1 * (|↑k|+|↑k|)^n) < r) &&
    (List.range k).all fun i =>
      (fastAux a b d (image (i+r*(i+1)) (k+r*k) n p)).1.all (digits r (n+1))

theorem tensorCore_sound (a b d r : ℤ) (m k : ℕ) (p : B)
    (hc : tensorCore a b d r m k p = true) :
    (bern a b d p).all (fun q => grid k (pad m q)) = true := by
  let n := max m (width p)
  simp only [tensorCore,Bool.and_eq_true,decide_eq_true_eq] at hc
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
  apply digits_pos r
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

def tensor (r : ℤ) (m n k : ℕ) (a b d : ℤ) (p : B) : Bool :=
  tensorCore a b d r m k (padB n (swap p))

theorem tensor_sound (r : ℤ) (m n k : ℕ) (a b d : ℤ) (p : B)
    (hc : tensor r m n k a b d p = true) : box m n k a b d p = true :=
  tensorCore_sound a b d r m k _ hc

end Spencer.Global.Bivar.Packed
