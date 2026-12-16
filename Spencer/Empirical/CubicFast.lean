module

public import Spencer.Empirical.CubicCheck

@[expose] public section

/-! # A single natural number inequality for all four Sylvester minors

Truncation of natural subtraction replaces several intermediate positivity
tests. A positive final product forces every earlier difference to be positive.
-/
namespace Spencer.Empirical.Cubic
open Spencer.Empirical.Trivariate

def gap (a b : ℕ) := (a-b)+(b-a)

def fast (p a b c d f g k h l m : ℕ) : Bool :=
  let A := 2*(a-p)
  let B := 2*A*(f-p) - gap b p * gap b p
  let C := 2*A*(h-p) - gap c p * gap c p
  let D := 2*A*(m-p) - gap d p * gap d p
  let U := A*g + p*(b+c)
  let U' := A*p + b*c + p*p
  let V := A*k + p*(b+d)
  let V' := A*p + b*d + p*p
  let W := A*l + p*(c+d)
  let W' := A*p + c*d + p*p
  let X := B*C-gap U U'*gap U U'
  let Y := B*D-gap V V'*gap V V'
  let Z := gap (B*W + U*V' + U'*V) (B*W' + U*V + U'*V')
  decide (Z*Z < X*Y)

def quickLane (w : ℕ) (p : Lane → ℕ) : Bool :=
  fast (2^w-1) (p .a) (p .b) (p .c) (p .d) (p .f) (p .g)
    (p .k) (p .h) (p .l) (p .m)

def quick (bits n m k : ℕ) (C : Trivariate.Box) (p : Lane → Scaled) : Bool :=
  decide C.Valid && allLanes (fits bits n m k C p) &&
    eager (fun i => (resolve p i).packed bits n m k C)
      (Surface.scan bits (quickLane bits) 24 ((m+2)*(n+2)*(k+2)))

private lemma gap_sq (a b : ℕ) :
    (↑(gap a b * gap a b):ℤ) = (a-b:ℤ)*(a-b:ℤ) := by
  rw [Nat.cast_mul]
  rcases le_total b a with h|h
  · have e : (gap a b:ℤ) = a-b := by unfold gap; omega
    rw [e]
  · have e : (gap a b:ℤ) = b-a := by unfold gap; omega
    rw [e]; ring

private lemma positive_sub_mul {a b c : ℕ} (h : 0 < a*b-c) : 0 < a ∧ 0 < b :=
  by
    constructor
    · by_contra! H; simp [Nat.le_zero.mp H] at h
    · by_contra! H; simp [Nat.le_zero.mp H] at h

private lemma dot (a b c d : ℕ) (h : 0 < a*b-gap c d * gap c d) :
    (↑(a*b-gap c d * gap c d):ℤ) = a*b - (c-d:ℤ)*(c-d:ℤ) := by
  rw [Nat.cast_sub (by omega),Nat.cast_mul,gap_sq]

private lemma diag (a p b c : ℕ) (h : 0 < 2*a*(b-p)-gap c p * gap c p) :
    (↑(2*a*(b-p)-gap c p * gap c p):ℤ) = 2*a*(b-p:ℤ) - (c-p:ℤ)*(c-p:ℤ) := by
  rw [dot _ _ _ _ h,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_sub (by have := (positive_sub_mul h).2; omega)]


private lemma mixed (A p b c g : ℕ) :
    ((↑(A*g+p*(b+c)):ℤ) - ↑(A*p+b*c+p*p)) =
      (A:ℤ)*(g-p:ℤ) - (b-p:ℤ)*(c-p:ℤ) := by
  push_cast
  ring

private lemma det (B U U' V V' W W' : ℕ) :
    (↑(gap (B*W+U*V'+U'*V) (B*W'+U*V+U'*V') *
        gap (B*W+U*V'+U'*V) (B*W'+U*V+U'*V')):ℤ) =
    let Q := (B:ℤ)*(W-W':ℤ) - (U-U':ℤ)*(V-V':ℤ)
    Q*Q := by
  rw [gap_sq]
  push_cast
  have e : (B:ℤ)*W+U*V'+U'*V-((B:ℤ)*W'+U*V+U'*V') =
      (B:ℤ)*(W-W':ℤ) - (U-U':ℤ)*(V-V':ℤ) := by ring
  rw [e]


set_option maxHeartbeats 1100000 in
theorem fast_sound (p a b c d f g k h l m : ℕ) (ht : fast p a b c d f g k h l m = true) :
    pd (a-p:ℤ) (b-p:ℤ) (c-p:ℤ) (d-p:ℤ) (f-p:ℤ) (g-p:ℤ)
       (k-p:ℤ) (h-p:ℤ) (l-p:ℤ) (m-p:ℤ) = true := by
  let A := 2*(a-p)
  let B := 2*A*(f-p) - gap b p * gap b p
  let C := 2*A*(h-p) - gap c p * gap c p
  let D := 2*A*(m-p) - gap d p * gap d p
  let U := A*g + p*(b+c)
  let U' := A*p + b*c + p*p
  let V := A*k + p*(b+d)
  let V' := A*p + b*d + p*p
  let W := A*l + p*(c+d)
  let W' := A*p + c*d + p*p
  let X := B*C-gap U U'*gap U U'
  let Y := B*D-gap V V'*gap V V'
  let Z := gap (B*W + U*V' + U'*V) (B*W' + U*V + U'*V')
  have hxy : Z*Z < X*Y := of_decide_eq_true ht
  have hn := positive_sub_mul (a:=X) (b:=Y) (c:=0) (by omega)

  have hB : 0 < B := (positive_sub_mul hn.1).1
  have hC : 0 < C := (positive_sub_mul hn.1).2
  have hD : 0 < D := (positive_sub_mul hn.2).2
  have hA : 0 < A := by have := (positive_sub_mul hB).1; omega
  have hA' : (A:ℤ) = 2*(a-p:ℤ) := by dsimp [A] at *; omega
  have ha : (0:ℤ) < A := by exact_mod_cast hA
  have hb : (0:ℤ) < B := by exact_mod_cast hB
  have hx : (0:ℤ) < X := by exact_mod_cast hn.1
  have hz : (↑(Z*Z):ℤ) < ↑(X*Y) := by exact_mod_cast hxy
  rw [Nat.cast_mul X Y,det B U U' V V' W W',dot _ _ _ _ hn.1,dot _ _ _ _ hn.2] at hz
  rw [dot _ _ _ _ hn.1] at hx
  rw [hA'] at ha
  rw [diag A p f b hB,hA'] at hb
  rw [diag A p f b hB,diag A p h c hC,mixed A p b c g,hA'] at hx
  dsimp only at hz
  rw [diag A p f b hB,diag A p h c hC,diag A p m d hD,mixed A p b c g,
    mixed A p b d k,mixed A p c d l,hA'] at hz
  simp only [pd,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨ha,hb⟩,hx⟩,hz⟩


theorem quickLane_pos {w : ℕ} (x y z : ℝ) (p : Lane → ℕ)
    (h : quickLane w p = true) :
    0 < (atTriple x y z).run (fun i => (unpack w (p i):ℝ)) := by
  apply testLane_pos
  have h₂ := Nat.two_pow_pos w
  unfold testLane unpack
  have h₁ : (↑((2:ℕ)^w)-1 : ℤ) = ↑((2:ℕ)^w-1) := by omega
  rw [h₁]
  exact fast_sound _ _ _ _ _ _ _ _ _ _ _ h

open Spencer.Empirical.Surface (Blend positive)
theorem quick_pos {bits n m k : ℕ} {C : Trivariate.Box} {p : Lane → Scaled}
    (h : quick bits n m k C p = true) {u x z : ℝ} (hc : C.Holds u x z)
    (s t w : ℝ) :
    0 < (atTriple s t w).run (fun i => (p i).val u x z) := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq,eager_eq] at h
  have hb (i : Lane) :=
    show (p i).den ∣ (common p) ∧ (resolve p i).testBound bits n m k C = true by
      simpa only [fits,Bool.and_eq_true,decide_eq_true_eq] using allLanes_true h.1.2 i
  have hp := positive h.1.1 (atTriple s t w) (quickLane_pos s t w) (resolve p) (fun i => (hb i).2) h.2 hc
  simp only [fun i => val_resolve p i (hb i).1,Blend.scaling] at hp
  exact pos_of_mul_pos_right hp (by exact_mod_cast Nat.zero_le (common p))

end Spencer.Empirical.Cubic
