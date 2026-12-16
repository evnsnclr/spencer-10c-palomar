module

public import Spencer.Empirical.TrivariateTest

@[expose] public section

/-! # Fast checks for three biased quadratic coefficient streams -/
namespace Spencer.Empirical.Trivariate

def strict (x : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.casesOn x (f 0) (fun k => f (k+1))

theorem strict_eq (x : ℕ) (f : ℕ → Bool) : strict x f = f x := by cases x <;> rfl

def testQuad (w x y z : ℕ) : Bool :=
  let d := 2^w-1
  decide (d < x && d < z && (d-y)*(d-y) < 4*(x-d)*(z-d))

theorem testQuad_sound (w x y z : ℕ) (h : testQuad w x y z = true) :
    Quad (unpack w x) (unpack w y) (unpack w z) := by
  simp only [testQuad,decide_eq_true_eq,Bool.and_eq_true] at h
  obtain ⟨⟨hx,hz⟩,hy⟩ := h
  unfold Quad unpack
  have hp := Nat.two_pow_pos w
  refine ⟨by omega,by omega,?_⟩
  by_cases hb : 2^w-1 ≤ y
  · left; omega
  right
  have he : (↑x-(↑((2:ℕ)^w)-1):ℤ) = ↑(x-(2^w-1)) := by omega
  have hf : (↑z-(↑((2:ℕ)^w)-1):ℤ) = ↑(z-(2^w-1)) := by omega
  have hg : (↑y-(↑((2:ℕ)^w)-1):ℤ) = -↑(2^w-1-y) := by omega
  rw [he,hf,hg,neg_mul_neg]
  exact_mod_cast hy

def fastTree (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | h+1, n, x, y, z =>
    if n ≤ 1 then testQuad w x y z
    else
      let k := n/2
      let s := (w+1)*k
      let m := 2^s - 1
      fastTree w h k (x &&& m) (y &&& m) (z &&& m) &&
      fastTree w h (n-k) (x >>> s) (y >>> s) (z >>> s)

theorem fastTree_sound (w d n x y z : ℕ) (h : fastTree w d n x y z = true) :
    tree w d n x y z = true := by
  induction d generalizing n x y z with
  | zero => simp [fastTree] at h
  | succ d ih =>
    rw [fastTree] at h
    rw [tree]
    split at h
    next h₁ =>
      rw [if_pos h₁,decide_eq_true_eq]
      exact testQuad_sound w x y z h
    next h₁ =>
      rw [if_neg h₁]
      simp only [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at h
      simp only [pow_mul,Bool.and_eq_true] at h
      rw [Bool.and_eq_true]
      exact ⟨ih _ _ _ _ h.1,ih _ _ _ _ h.2⟩

def fastTest (bits n m k : ℕ) (C : Box) (p q r : Code) : Bool :=
  decide C.Valid && p.testBound bits n m k C && q.testBound bits n m k C &&
  r.testBound bits n m k C &&
  strict (p.packed bits n m k C) fun a =>
  strict (q.packed bits n m k C) fun b =>
  strict (r.packed bits n m k C) fun c =>
  fastTree bits 24 ((m+2)*(n+2)*(k+2)) a b c

theorem fastTest_sound (bits n m k : ℕ) (C : Box) (p q r : Code)
    (h : fastTest bits n m k C p q r = true) : Code.test bits n m k C p q r = true := by
  simp only [fastTest,strict_eq,Bool.and_eq_true] at h
  simp only [Code.test,Bool.and_eq_true]
  exact ⟨h.1,
    fastTree_sound _ _ _ _ _ _ h.2⟩

end Spencer.Empirical.Trivariate
