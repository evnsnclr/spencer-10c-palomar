module

public import Spencer.Global.BivarPriceForm

@[expose] public section

/-! # Adaptive dyadic certificates of finite disjunctions of polynomial signs -/
namespace Spencer.Closing.Check
open Set Global.Bivar

structure Rect where
  a : ℤ
  b : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

def Rect.has (p : Rect) (x z : ℝ) : Prop :=
  x ∈ Icc ((p.a:ℝ)/p.d) ((p.b:ℝ)/p.d) ∧ z ∈ Icc ((p.e:ℝ)/p.g) ((p.f:ℝ)/p.g)

def Rect.cutX (p : Rect) (upper : Bool) : Rect :=
  if upper then { p with a := p.a+p.b, b := 2*p.b, d := 2*p.d }
  else { p with a := 2*p.a, b := p.a+p.b, d := 2*p.d }

def Rect.cutZ (p : Rect) (upper : Bool) : Rect :=
  if upper then { p with e := p.e+p.f, f := 2*p.f, g := 2*p.g }
  else { p with e := 2*p.e, f := p.e+p.f, g := 2*p.g }

lemma Rect.hasX {p : Rect} {x z : ℝ} (h : p.has x z) :
    (p.cutX false).has x z ∨ (p.cutX true).has x z := by
  obtain ⟨⟨ha,hb⟩,hz⟩ := h
  rcases le_total x (((p.a:ℝ)+p.b)/(2*p.d)) with h|h
  · left
    refine ⟨⟨?_,?_⟩,hz⟩
    · simpa [cutX,mul_div_mul_left] using ha
    · simpa [cutX] using h
  · right
    refine ⟨⟨?_,?_⟩,hz⟩
    · simpa [cutX] using h
    · simpa [cutX,mul_div_mul_left] using hb

lemma Rect.hasZ {p : Rect} {x z : ℝ} (h : p.has x z) :
    (p.cutZ false).has x z ∨ (p.cutZ true).has x z := by
  obtain ⟨hx,⟨ha,hb⟩⟩ := h
  rcases le_total z (((p.e:ℝ)+p.f)/(2*p.g)) with h|h
  · left
    refine ⟨hx,⟨?_,?_⟩⟩
    · simpa [cutZ,mul_div_mul_left] using ha
    · simpa [cutZ] using h
  · right
    refine ⟨hx,⟨?_,?_⟩⟩
    · simpa [cutZ] using h
    · simpa [cutZ,mul_div_mul_left] using hb

def Rect.sign (p : Rect) (v : Form) : Bool :=
  let bound := v.code.bound * (p.d+p.d)^v.code.n * (p.g+p.g)^v.code.m
  let bits := bound.toNat.log2 + 1
  v.code.test bits p.a p.b p.d p.e p.f p.g

lemma Rect.sign_pos {p : Rect} {v : Form} {x z : ℝ} (h : p.has x z)
    (hv : p.sign v = true) : 0 < v.val x z := by
  apply Form.val_pos
  exact Packed.Circuit.test_pos _ _ _ _ _ _ _ _ hv x z h.1 h.2

abbrev Claim := List (List Form)

def holds (c : Claim) (x z : ℝ) : Prop := ∃ l ∈ c, ∀ v ∈ l, 0 < v.val x z

inductive Plan where
  | leaf : ℕ → Plan
  | x : Plan → Plan → Plan
  | z : Plan → Plan → Plan

def run (c : Claim) : Plan → Rect → Bool
  | .leaf i,p => match c[i]? with
    | none => false
    | some l => l.all p.sign
  | .x l r,p => run c l (p.cutX false) && run c r (p.cutX true)
  | .z l r,p => run c l (p.cutZ false) && run c r (p.cutZ true)

theorem sound (c : Claim) (plan : Plan) (p : Rect) (hr : run c plan p = true)
    {x z : ℝ} (h : p.has x z) : holds c x z := by
  induction plan generalizing p with
  | leaf i =>
    rw [run] at hr
    split at hr
    · contradiction
    next l h₀ =>
      exact ⟨l,List.mem_of_getElem? h₀,fun v hv =>
        Rect.sign_pos h (List.all_eq_true.mp hr v hv)⟩
  | x _ _ il ir =>
    rw [run,Bool.and_eq_true] at hr
    exact (Rect.hasX h).elim (il _ hr.1) (ir _ hr.2)
  | z _ _ il ir =>
    rw [run,Bool.and_eq_true] at hr
    exact (Rect.hasZ h).elim (il _ hr.1) (ir _ hr.2)

end Spencer.Closing.Check
