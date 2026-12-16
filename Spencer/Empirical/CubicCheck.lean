module

public import Spencer.Empirical.CubicSylvester
public import Spencer.Empirical.SurfaceTree

@[expose] public section

/-! # Packed Sylvester tests on a full tensor of Bernstein controls -/
namespace Spencer.Empirical.Cubic
open Set Spencer.Empirical.Trivariate
open Spencer.Empirical.Surface (Blend scan positive)

inductive Lane
  | a | b | c | d | f | g | k | h | l | m
  deriving DecidableEq

def lanes {α : Type} (a b c d f g k h l m : α) : Lane → α
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .f => f
  | .g => g
  | .k => k
  | .h => h
  | .l => l
  | .m => m

def allLanes (p : Lane → Bool) : Bool :=
  p .a && p .b && p .c && p .d && p .f && p .g && p .k && p .h && p .l && p .m

theorem allLanes_true {p : Lane → Bool} (h : allLanes p = true) (i : Lane) : p i = true := by
  simp only [allLanes,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hf⟩,hg⟩,hk⟩,hh⟩,hl⟩,hm⟩ := h
  cases i <;> assumption

def testLane (w : ℕ) (p : Lane → ℕ) : Bool :=
  pd (unpack w (p .a)) (unpack w (p .b)) (unpack w (p .c)) (unpack w (p .d))
    (unpack w (p .f)) (unpack w (p .g)) (unpack w (p .k))
    (unpack w (p .h)) (unpack w (p .l)) (unpack w (p .m))

noncomputable def atTriple (x y z : ℝ) : Blend Lane where
  run p := scalar x y z (p .a) (p .b) (p .c) (p .d) (p .f)
    (p .g) (p .k) (p .h) (p .l) (p .m)
  linear := by intro a b c d; unfold scalar; ring

theorem testLane_pos {w : ℕ} (x y z : ℝ)
    (p : Lane → ℕ) (h : testLane w p = true) :
    0 < (atTriple x y z).run (fun i => (unpack w (p i):ℝ)) :=
  pd_pos h x y z

def common (p : Lane → Scaled) : ℕ :=
  let m := fun i j => Nat.lcm (p i).den (p j).den
  Nat.lcm (Nat.lcm (m .a .b) (m .c .d)) (Nat.lcm (m .f .g) (Nat.lcm (m .k .h) (m .l .m)))

def resolve (p : Lane → Scaled) (i : Lane) : Code :=
  Code.scale (common p / (p i).den:ℕ) (p i).code

def fits (bits n m k : ℕ) (C : Trivariate.Box) (p : Lane → Scaled) (i : Lane) :=
  decide ((p i).den ∣ common p) && (resolve p i).testBound bits n m k C

def eager (p : Lane → ℕ) (f : (Lane → ℕ) → Bool) : Bool :=
  strict (p .a) fun a => strict (p .b) fun b => strict (p .c) fun c =>
  strict (p .d) fun d => strict (p .f) fun v => strict (p .g) fun g =>
  strict (p .k) fun k => strict (p .h) fun h => strict (p .l) fun l =>
  strict (p .m) fun m => f (lanes a b c d v g k h l m)

theorem eager_eq (p : Lane → ℕ) (f : (Lane → ℕ) → Bool) : eager p f = f p := by
  simp only [eager,strict_eq]
  congr 1; funext i; cases i <;> rfl

def check (bits n m k : ℕ) (C : Trivariate.Box) (p : Lane → Scaled) : Bool :=
  decide C.Valid && allLanes (fits bits n m k C p) &&
    eager (fun i => (resolve p i).packed bits n m k C)
      (scan bits (testLane bits) 24 ((m+2)*(n+2)*(k+2)))

theorem val_resolve (p : Lane → Scaled) (i : Lane) (hd : (p i).den ∣ (common p))
    (u x z : ℝ) : value (resolve p i).poly u x z = (common p) * (p i).val u x z := by
  change value (Trivariate.times ((common p) / (p i).den:ℕ) (p i).num) u x z = _
  have hp : 0 < ((p i).den:ℝ) := by exact_mod_cast (p i).pos
  have he : (((common p) / (p i).den:ℕ):ℝ) = ((common p):ℝ)/(p i).den := by
    apply (eq_div_iff hp.ne').mpr
    exact_mod_cast Nat.div_mul_cancel hd
  rw [value_times,Int.cast_natCast,he,Scaled.val]
  ring

theorem check_pos {bits n m k : ℕ} {C : Trivariate.Box} {p : Lane → Scaled}
    (h : check bits n m k C p = true) {u x z : ℝ} (hc : C.Holds u x z)
    (s t w : ℝ) :
    0 < (atTriple s t w).run (fun i => (p i).val u x z) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,eager_eq] at h
  have hb (i : Lane) :=
    show (p i).den ∣ (common p) ∧ (resolve p i).testBound bits n m k C = true by
      simpa only [fits,Bool.and_eq_true,decide_eq_true_eq] using allLanes_true h.1.2 i
  have hp := positive h.1.1 (atTriple s t w) (testLane_pos s t w) (resolve p) (fun i => (hb i).2) h.2 hc
  simp only [fun i => val_resolve p i (hb i).1,Blend.scaling] at hp
  exact pos_of_mul_pos_right hp (by exact_mod_cast Nat.zero_le (common p))

end Spencer.Empirical.Cubic
