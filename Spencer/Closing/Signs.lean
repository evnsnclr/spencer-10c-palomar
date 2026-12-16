module

public import Spencer.Closing.Check
public import Spencer.Closing.Data

@[expose] public section

/-! # Polynomial conditions on a single cutoff interval -/
namespace Spencer.Closing
open Set Global.Bivar Check

structure Values (α : Type) where
  Y : α
  S : α
  W : α
  B : α

structure Rates (α : Type) where
  u : α
  v : α
  a : α
  f : α
  m : α
  g : α

inductive Role
  | regular
  | fixed
  | tail

inductive Region
  | low
  | middle
  | high

noncomputable def Values.val (p : Values Form) (x z : ℝ) : Values ℝ :=
  ⟨p.Y.val x z,p.S.val x z,p.W.val x z,p.B.val x z⟩

noncomputable def Rates.val (p : Rates Form) (x z : ℝ) : Rates ℝ :=
  ⟨p.u.val x z,p.v.val x z,p.a.val x z,p.f.val x z,p.m.val x z,p.g.val x z⟩

noncomputable section
def Role.target (r : Role) (s w : ℝ) : ℝ := match r with
  | .regular => min s w
  | .fixed => s
  | .tail => w

def Region.inside (r : Region) (c : Rates ℝ) (δ : ℝ) : Prop := match r with
  | .low => 0 < δ ∧ δ ≤ c.u
  | .middle => δ ∈ Icc c.u c.v
  | .high => c.v ≤ δ

def Rates.eta (c : Rates ℝ) (δ : ℝ) := c.a + c.f * δ
def Rates.mu (c : Rates ℝ) (δ : ℝ) := c.m + c.g * δ

def Values.pay (h : Values ℝ) (c : Rates ℝ) (δ : ℝ) :=
  (1-c.eta δ)*h.S + (1+d*c.eta δ)*δ*h.Y + c.mu δ*h.B
end

namespace Signs

def one := Form.scalar 1
def two := Form.scalar 2
def four := Form.scalar 4
def D := Form.input [[141]] 59 (by decide)

@[simp] theorem val_D (x z : ℝ) : D.val x z = d := by
  change eval [[141]] x z / ((59:ℕ):ℝ) = _
  norm_num [eval,ueval,d]

def A (h : Values Form) (c : Rates Form) := (one-c.a)*h.S + c.m*h.B
def L (h : Values Form) (c : Rates Form) := (one+D*c.a)*h.Y
def M (h : Values Form) (c : Rates Form) := L h c - c.f*h.S + c.g*h.B
def J (h : Values Form) (c : Rates Form) := D*c.f*h.Y

def lo (h : Values Form) (c : Rates Form) : Role → Claim
  | .regular => [[A h c,A h c+(L h c-one)*c.u],[A h c,A h c+(L h c-one)*h.W]]
  | .fixed => [[A h c,A h c+(L h c-one)*c.u]]
  | .tail => [[A h c-h.W]]

def hi (h : Values Form) (c : Rates Form) : Role → Claim
  | .regular => [[A h c+(L h c-one)*c.v,A h c+(L h c-one)*h.W],[A h c+L h c*c.v-h.W]]
  | .fixed => [[A h c+(L h c-one)*c.v,L h c-one]]
  | .tail => [[A h c+L h c*c.v-h.W]]

def quad (u v a m j : Form) : Claim :=
  [[m+two*j*u,a+m*u+j*u*u],
   [-m-two*j*v,a+m*v+j*v*v],
   [four*j*a-m*m]]

def mid (h : Values Form) (c : Rates Form) : Role → Claim
  | .fixed => quad c.u c.v (A h c) (M h c-one) (J h c)
  | .tail => quad c.u c.v (A h c-h.W) (M h c) (J h c)
  | .regular =>
    quad c.u c.v (A h c) (M h c-one) (J h c) ++
    quad c.u c.v (A h c-h.W) (M h c) (J h c) ++
    [[one-M h c-two*J h c*h.W, M h c+two*J h c*h.W,
      A h c+(M h c-one)*h.W+J h c*h.W*h.W]]

def claim (h : Values Form) (c : Rates Form) (r : Role) : Region → Claim
  | .low => lo h c r
  | .middle => mid h c r
  | .high => hi h c r

def rank (W R H : Form) (c : Rates Form) : Region → Claim
  | .low => [[W-c.u]]
  | .middle => [[W-c.v],[D*(c.a+c.f*c.u)*H-R],[D*(c.a+c.f*W)*H-R]]
  | .high => [[D*c.a*H-R]]

lemma holds_one {p : Form} {x z : ℝ} :
    holds [[p]] x z ↔ 0 < p.val x z := by simp [holds]

lemma holds_cons {l : List Form} {c : Claim} {x z : ℝ} :
    holds (l :: c) x z ↔ (∀ v ∈ l, 0 < v.val x z) ∨ holds c x z := by
  simp only [holds,List.mem_cons]
  constructor
  · rintro ⟨w,hw,hu⟩
    rcases hw with rfl|hw
    · exact Or.inl hu
    · exact Or.inr ⟨w,hw,hu⟩
  · rintro (hu|⟨w,hw,hu⟩)
    · exact ⟨l,Or.inl rfl,hu⟩
    · exact ⟨w,Or.inr hw,hu⟩

lemma holds_append {c c' : Claim} {x z : ℝ} :
    holds (c ++ c') x z ↔ holds c x z ∨ holds c' x z := by
  simp only [holds,List.mem_append]
  constructor
  · rintro ⟨w,hw,hu⟩
    rcases hw with hw|hw
    · exact Or.inl ⟨w,hw,hu⟩
    · exact Or.inr ⟨w,hw,hu⟩
  · rintro (⟨w,hw,hu⟩|⟨w,hw,hu⟩)
    · exact ⟨w,Or.inl hw,hu⟩
    · exact ⟨w,Or.inr hw,hu⟩

end Signs
end Spencer.Closing
