module

public import Spencer.Global.BivarDirectShape

@[expose] public section

/-!
# Homogeneous evaluation of an integer polynomial expression

A circuit carries a proof that its fast evaluator yields the same answer
as the expanded polynomial at every pair of rational inputs. Evaluation
of a product does not materialize the coefficient convolution.
-/
namespace Spencer.Global.Bivar.Packed

theorem hom_eval (x y : ℤ) (hy : 0 < y) (n : ℕ) (p : U) (h : p.length ≤ n) :
    (hom x y n p : ℝ) = ueval p (x/y) * (y:ℝ)^n := by
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  induction p generalizing n with
  | nil => simp [hom_nil,ueval]
  | cons a p ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [hom,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_mul,ih n (by simpa using h),
        ueval,pow_succ]
      field_simp

theorem image_eval (z w : ℤ) (hw : 0 < w) (m : ℕ) (p : B) (h : Fits m p) (u : ℝ) :
    ueval (image z w m p) u = eval p u (z/w) * (w:ℝ)^m := by
  induction p with
  | nil => simp [image,ueval,eval]
  | cons a p ih =>
    change (hom z w m a:ℝ) + u * ueval (image z w m p) u = _
    rw [hom_eval z w hw _ a (h a (by simp)),ih (fun c hc => h c (by simp [hc])),eval]
    ring

theorem homogeneous_eval (x y z w : ℤ) (hy : 0 < y) (hw : 0 < w)
    (n m : ℕ) (p : B) (h : p.length ≤ n) (hs : Fits m p) :
    (hom x y n (image z w m p) : ℝ) =
      eval p (x/y) (z/w) * (y:ℝ)^n * (w:ℝ)^m := by
  rw [hom_eval _ _ hy _ _ (by simpa [image] using h),image_eval _ _ hw _ _ hs]
  ring

structure Circuit where
  poly : B
  n : ℕ
  m : ℕ
  bound : ℤ
  run : ℤ → ℤ → ℤ → ℤ → ℤ
  height : poly.length ≤ n
  fits : Fits m poly
  wm : 0 < m
  norm : total poly ≤ bound
  spec : ∀ x y z w : ℤ, 0 < y → 0 < w →
    (run x y z w : ℝ) = eval poly (x/y) (z/w) * (y:ℝ)^n * (w:ℝ)^m

namespace Circuit

def input (p : B) : Circuit where
  poly := p
  n := p.length
  m := max 1 (width p)
  bound := total p
  run x y z w := hom x y p.length (image z w (max 1 (width p)) p)
  height := le_rfl
  fits := (fits_width p).mono (le_max_right _ _)
  wm := by omega
  norm := le_rfl
  spec x y z w hy hw := homogeneous_eval x y z w hy hw _ _ p le_rfl
    ((fits_width p).mono (le_max_right 1 _))

def times (a : ℤ) (p : Circuit) : Circuit where
  poly := scale a p.poly
  n := p.n
  m := p.m
  bound := |a| * p.bound
  run x y z w := a * p.run x y z w
  height := by simpa [scale] using p.height
  fits := p.fits.scale a
  wm := p.wm
  norm := by rw [total_scale]; exact mul_le_mul_of_nonneg_left p.norm (abs_nonneg a)
  spec x y z w hy hw := by rw [Int.cast_mul,p.spec _ _ _ _ hy hw,eval_scale]; ring

def stretch (p : Circuit) (n m : ℕ) (x y z w : ℤ) : ℤ :=
  p.run x y z w * y^(n-p.n) * w^(m-p.m)

theorem stretch_spec (p : Circuit) (n m : ℕ) (hn : p.n ≤ n) (hm : p.m ≤ m)
    (x y z w : ℤ) (hy : 0 < y) (hw : 0 < w) :
    (p.stretch n m x y z w : ℝ) = eval p.poly (x/y) (z/w) * (y:ℝ)^n * (w:ℝ)^m := by
  rw [stretch,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,p.spec _ _ _ _ hy hw]
  have h1 : (y:ℝ)^p.n * (y:ℝ)^(n-p.n) = (y:ℝ)^n := by rw [← pow_add,Nat.add_sub_of_le hn]
  have h2 : (w:ℝ)^p.m * (w:ℝ)^(m-p.m) = (w:ℝ)^m := by rw [← pow_add,Nat.add_sub_of_le hm]
  rw [← h1,← h2]
  ring

def plus (p q : Circuit) : Circuit where
  poly := add p.poly q.poly
  n := max p.n q.n
  m := max p.m q.m
  bound := p.bound+q.bound
  run x y z w := p.stretch (max p.n q.n) (max p.m q.m) x y z w +
    q.stretch (max p.n q.n) (max p.m q.m) x y z w
  height := by rw [height_add]; exact max_le_max p.height q.height
  fits := (p.fits.mono (le_max_left _ _)).add (q.fits.mono (le_max_right _ _))
  wm := p.wm.trans_le (le_max_left _ _)
  norm := (total_add _ _).trans (add_le_add p.norm q.norm)
  spec x y z w hy hw := by
    rw [Int.cast_add,p.stretch_spec _ _ (le_max_left _ _) (le_max_left _ _) _ _ _ _ hy hw,
      q.stretch_spec _ _ (le_max_right _ _) (le_max_right _ _) _ _ _ _ hy hw,eval_add]
    ring

def product (p q : Circuit) : Circuit where
  poly := mul p.poly q.poly
  n := p.n+q.n
  m := p.m+q.m
  bound := p.bound*q.bound
  run x y z w := p.run x y z w * q.run x y z w
  height := (height_mul _ _).trans (Nat.add_le_add p.height q.height)
  fits := p.fits.mul q.fits
  wm := Nat.add_pos_left p.wm _
  norm := (total_mul _ _).trans
    (mul_le_mul p.norm q.norm (total_nonneg _) ((total_nonneg _).trans p.norm))
  spec x y z w hy hw := by
    rw [Int.cast_mul,p.spec _ _ _ _ hy hw,q.spec _ _ _ _ hy hw,
      eval_mul,pow_add,pow_add]
    ring

end Circuit
end Spencer.Global.Bivar.Packed
