module

public import Spencer.Global.BivarDirect

@[expose] public section

/-!
# Exact quadratic positivity checks on a packed table

A radix digit encodes an integer shifted by a fixed bias. The table is
bisected recursively to keep the machine arithmetic close to linear.
-/
namespace Spencer.Empirical.Trivariate
open Spencer.Global.Bivar Spencer.Global.Bivar.Packed

inductive Every {α : Type} (P : α → α → α → Prop) : List α → List α → List α → Prop
  | nil : Every P [] [] []
  | cons {a b c : α} {p q r : List α} : P a b c → Every P p q r → Every P (a::p) (b::q) (c::r)

variable {α : Type} {P : α → α → α → Prop} {a b c p q r : List α}

theorem Every.append (h : Every P a b c) (h' : Every P p q r) :
    Every P (a++p) (b++q) (c++r) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem Every.cut (h : Every P (a++p) (b++q) (c++r))
    (hab : a.length = b.length) (hac : a.length = c.length) :
    Every P a b c ∧ Every P p q r := by
  induction a generalizing b c with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp hab.symm
    have : c = [] := List.length_eq_zero_iff.mp hac.symm
    subst b c
    exact ⟨.nil,h⟩
  | cons x a ih =>
    cases b with
    | nil => simp at hab
    | cons y b =>
      cases c with
      | nil => simp at hac
      | cons z c =>
        simp only [List.cons_append] at h
        cases h with
        | cons h hs =>
          obtain ⟨k,l⟩ := ih hs (by simpa using hab) (by simpa using hac)
          exact ⟨.cons h k,l⟩

def Quad (x y z : ℤ) : Prop :=
  0 < x ∧ 0 < z ∧ (0 ≤ y ∨ y*y < 4*x*z)

instance (x y z : ℤ) : Decidable (Quad x y z) := by unfold Quad; infer_instance

theorem Quad.pos {x y z : ℤ} (h : Quad x y z) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < (1-u)^2*x+(1-u)*u*y+u^2*z := by
  have hx : 0 < (x:ℝ) := by exact_mod_cast h.1
  have hz : 0 < (z:ℝ) := by exact_mod_cast h.2.1
  have hu' := sub_nonneg.mpr hu.2
  rcases hu.1.eq_or_lt with hu₀|hu₀
  · simpa [← hu₀] using hx
  rcases h.2.2 with h|h
  · have hy : 0 ≤ (y:ℝ) := by exact_mod_cast h
    positivity
  · have hy : (y:ℝ)*y < 4*x*z := by exact_mod_cast h
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*(x:ℝ) by positivity)
    have h₀ := mul_pos (pow_pos hu₀ 2) (sub_pos.mpr hy)
    linarith only [h₀,sq_nonneg (2*x*(1-u)+y*u)]

def load (w n : ℕ) (x : ℤ) := (x+↑((2^w-1)*quickWeight w n)).toNat
def unpack (w : ℕ) (x : ℕ) : ℤ := x - (↑((2:ℕ)^w)-1 : ℤ)
def tree (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | h+1, n, x, y, z =>
    if n ≤ 1 then decide (Quad (unpack w x) (unpack w y) (unpack w z))
    else
      let k := n/2
      let r := (2^(w+1))^k
      tree w h k (x%r) (y%r) (z%r) && tree w h (n-k) (x/r) (y/r) (z/r)

def Bounded (w : ℕ) (p : U) : Prop := 2*norm p < ↑((2:ℕ)^(w+1))

theorem bias_lt (w : ℕ) (p : U) (h : Bounded w p) :
    bias w p < (↑((2:ℕ)^(w+1)):ℤ)^p.length := by
  unfold Bounded at h
  induction p with
  | nil => simp [bias,weight,encode]
  | cons c p ih =>
    rw [norm] at h
    let r : ℤ := ↑((2:ℕ)^(w+1))
    specialize ih (by linarith [abs_nonneg c])
    have he : r=2*↑((2:ℕ)^w) := by simp [r,pow_succ']
    have hc : c + (↑((2:ℕ)^w)-1 : ℤ) < r := by
      change 2*(|c|+norm p) < r at h
      linarith only [h,he,le_abs_self c,norm_nonneg p]
    rw [bias_cons,List.length_cons,pow_succ' (_:ℤ) p.length]
    have h1 : 0 < r := by unfold r; positivity
    have h2 := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt ih) h1.le
    change r * _ ≤ r * _ at h2
    change _ + r * _ < r * r^p.length
    linarith only [h2,hc]

theorem bias_append (w : ℕ) (p q : U) :
    bias w (p++q) = bias w p + (↑((2:ℕ)^(w+1)):ℤ)^p.length*bias w q := by
  induction p with
  | nil => simp [bias,weight,encode]
  | cons c p ih =>
    rw [List.cons_append,bias_cons,ih,bias_cons,List.length_cons,pow_succ']
    ring

theorem Bounded.split {w : ℕ} {p : U} (h : Bounded w p) (k : ℕ) :
    Bounded w (p.take k) ∧ Bounded w (p.drop k) := by
  unfold Bounded at *
  have hn := norm_cat (p.take k) (p.drop k)
  rw [List.take_append_drop] at hn
  constructor <;> linarith [norm_nonneg (p.take k),norm_nonneg (p.drop k)]

theorem divide_bias {w k : ℕ} {p : U} (h : Bounded w p) (hk : k ≤ p.length) :
    let r := (2^(w+1))^k
    (bias w p).toNat % r = (bias w (p.take k)).toNat ∧
    (bias w p).toNat / r = (bias w (p.drop k)).toNat := by
  obtain ⟨ha,hb⟩ := h.split k
  have lo := (bias_bounds w _ ha).1
  have hi := bias_lt w _ ha
  have low := (bias_bounds w _ hb).1
  have he := bias_append w (p.take k) (p.drop k)
  rw [List.take_append_drop,List.length_take,min_eq_left hk] at he
  rw [List.length_take,min_eq_left hk] at hi
  let r := (2^(w+1))^k
  have hr : 0 < r := by unfold r; positivity
  have hv : (bias w (p.take k)).toNat < r := by
    rw [Int.toNat_lt lo]
    simpa [r] using hi
  have he' : (bias w p).toNat = (bias w (p.take k)).toNat + r*(bias w (p.drop k)).toNat := by
    rw [he,Int.toNat_add lo (mul_nonneg (by positivity) low),Int.toNat_mul (by positivity) low]
    rw [← Int.natCast_pow,Int.toNat_natCast]
  change _ % r = _ ∧ _ / r = _
  rw [he',Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hr,Nat.mod_eq_of_lt hv,Nat.div_eq_of_lt hv,zero_add]
  exact ⟨rfl,rfl⟩

theorem unpack_one {w : ℕ} {x : ℤ} (h : Bounded w [x]) :
    unpack w (bias w [x]).toNat = x := by
  rw [unpack,Int.toNat_of_nonneg (bias_bounds w _ h).1,bias_cons]
  simp [bias,encode,weight]

theorem tree_sound {w n : ℕ} {x y z : U} (h : ℕ)
    (hx : Bounded w x) (hy : Bounded w y) (hz : Bounded w z)
    (lx : x.length = n) (ly : y.length = n) (lz : z.length = n)
    (hc : tree w h n (bias w x).toNat (bias w y).toNat (bias w z).toNat = true) :
    Every Quad x y z := by
  induction h generalizing n x y z with
  | zero => simp [tree] at hc
  | succ h ih =>
    rw [tree] at hc
    split at hc
    next h₁ =>
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
      · rw [List.length_eq_zero_iff.mp lx,List.length_eq_zero_iff.mp ly,List.length_eq_zero_iff.mp lz]
        exact .nil
      · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp lx
        obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp ly
        obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp lz
        have ht := of_decide_eq_true hc
        rw [unpack_one hx,unpack_one hy,unpack_one hz] at ht
        exact .cons ht .nil
    next h₁ =>
      let k := n/2
      have hk : k ≤ n := Nat.div_le_self _ _
      obtain ⟨x1,x2⟩ := divide_bias hx (hk.trans_eq lx.symm)
      obtain ⟨y1,y2⟩ := divide_bias hy (hk.trans_eq ly.symm)
      obtain ⟨z1,z2⟩ := divide_bias hz (hk.trans_eq lz.symm)
      dsimp only at hc
      rw [Bool.and_eq_true,x1,x2,y1,y2,z1,z2] at hc
      have H1 := ih (n:=k) (hx.split k).1 (hy.split k).1 (hz.split k).1
        (by simp [lx,min_eq_left hk]) (by simp [ly,min_eq_left hk])
        (by simp [lz,min_eq_left hk]) hc.1
      have H2 := ih (n:=n-k) (hx.split k).2 (hy.split k).2 (hz.split k).2
        (by simp [lx]) (by simp [ly]) (by simp [lz]) hc.2
      simpa using H1.append H2

end Spencer.Empirical.Trivariate
