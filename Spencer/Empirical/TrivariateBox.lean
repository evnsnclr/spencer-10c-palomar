module

public import Spencer.Empirical.TrivariateBlend

@[expose] public section

/-! # Tensor products on closed rational boxes -/
namespace Spencer.Empirical.Trivariate
open Set Spencer.Global Spencer.Global.Bivar Spencer.Global.Bivar.Packed

structure Box where
  a : ℤ
  b : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ

namespace Box

variable (C : Box)

def Valid : Prop :=
  0 ≤ C.a ∧ C.a < C.b ∧ C.b ≤ C.d ∧
  0 ≤ C.e ∧ C.e < C.f ∧ C.f ≤ C.g ∧
  0 ≤ C.h ∧ C.h < C.i ∧ C.i ≤ C.j

instance : Decidable C.Valid := by unfold Valid; infer_instance

def Holds (u x z : ℝ) : Prop :=
  u ∈ Icc ((C.a:ℝ)/C.d) ((C.b:ℝ)/C.d) ∧
  x ∈ Icc ((C.e:ℝ)/C.g) ((C.f:ℝ)/C.g) ∧
  z ∈ Icc ((C.h:ℝ)/C.j) ((C.i:ℝ)/C.j)

def block (n m : ℕ) (p : B) :=
  columns C.e C.f C.g (m+1) (bern C.a C.b C.d (padB (n+1) p))

def shape (n m : ℕ) (p : B) := p.length ≤ n+1 ∧ Fits (m+1) p

theorem padding {p : B} {n m : ℕ} (hp : shape n m p) :
    (padB (n+1) p).length = n+1 := by
  have := hp.1
  simp only [padB,List.length_append,List.length_replicate]
  omega

theorem block_length {p : B} {n m : ℕ} (hp : shape n m p) :
    (C.block n m p).length = (m+2)*(n+2) := by
  rw [block,length_columns _ _ _ ((hp.2.padB _).bern (by omega) _ _ _),length_bern,padding hp]

theorem pair_abs {a b d : ℤ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ d) :
    |a| + |b| ≤ |d| + |d| := by
  rw [abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ b by omega),abs_of_nonneg (show 0 ≤ d by omega)]
  omega

def factor (n m : ℕ) := (C.d+C.d)^(n+1) * (C.g+C.g)^(m+1)

theorem factor_pos (hC : C.Valid) (n m : ℕ) : 0 < C.factor n m := by
  obtain ⟨ha,hab,hb,he,hef,hf,_⟩ := hC
  have hd : 0 < C.d := by omega
  have hg : 0 < C.g := by omega
  unfold factor; positivity

theorem block_norm (hC : C.Valid) {p : B} {n m : ℕ} (hp : shape n m p) :
    norm (C.block n m p) ≤ total p * C.factor n m := by
  obtain ⟨ha,hab,hb,he,hef,hf,_⟩ := hC
  have hd : 0 < C.d := by omega
  have hg : 0 < C.g := by omega
  have hi := (estimate_outer C.a C.b C.d (padB (n+1) p)).1.trans
    (estimate_bound _ _ _ _ (pair_abs ha hab hb)).1
  rw [norm_map,total_padB,List.length_map,padding hp,abs_of_pos hd] at hi
  have h₁ := (norm_columns C.e C.f C.g (pair_abs he hef hf)
    ((hp.2.padB (n+1)).bern (by omega) C.a C.b C.d)).trans
    (mul_le_mul_of_nonneg_right hi (by positivity))
  rw [abs_of_pos hg,mul_assoc] at h₁
  exact h₁

theorem block_pos (hC : C.Valid) {p q r : B} {n m : ℕ} {u x z w : ℝ}
    (hx : C.Holds u x z) (hw : w ∈ Icc (0:ℝ) 1)
    (hp : shape n m p) (hq : shape n m q) (hr : shape n m r)
    (h : Every Quad (C.block n m p) (C.block n m q) (C.block n m r)) :
    Good w (fun c => eval c u x) p q r := by
  obtain ⟨ha,hab,hb,he,hef,hf,_⟩ := hC
  have hd : 0 < C.d := by omega
  have hg : 0 < C.g := by omega
  change 0 < mix _ (eval p u x) (eval q u x) (eval r u x)
  rw [← eval_padB (n+1) p,← eval_padB (n+1) q,← eval_padB (n+1) r]
  apply bern_pos hab hd hx.1
  exact columns_pos hef hg hx.2.1 hw
    ((hp.2.padB _).bern (by omega) _ _ _) ((hq.2.padB _).bern (by omega) _ _ _)
    ((hr.2.padB _).bern (by omega) _ _ _)
    (by rw [length_bern,length_bern,padding hp,padding hq])
    (by rw [length_bern,length_bern,padding hp,padding hr]) h

def flat (n m : ℕ) : T → U
  | [] => []
  | c::p => C.block n m c ++ flat n m p

theorem flat_length {p : T} {n m : ℕ} (hp : Fits2 n m p) :
    (C.flat n m p).length = (m+2)*(n+2)*p.length := by
  induction p with
  | nil => simp [flat]
  | cons c p ih =>
    rw [flat,List.length_append,C.block_length (p:=c) (n:=n) (m:=m) (hp c (by simp)),
      ih (fun q hq => hp q (by simp [hq])),List.length_cons,mul_add _ p.length 1,mul_one,add_comm]

theorem flat_norm (hC : C.Valid) {p : T} {n m : ℕ} (hp : Fits2 n m p) :
    norm (C.flat n m p) ≤ mass p * C.factor n m := by
  induction p with
  | nil => simp [flat,norm,mass]
  | cons c p ih =>
    rw [flat,norm_cat,mass,add_mul]
    exact add_le_add (C.block_norm hC (hp c (by simp))) (ih (fun q hq => hp q (by simp [hq])))

theorem flat_pos (hC : C.Valid) {p q r : T} {n m : ℕ} {u x z w : ℝ}
    (hx : C.Holds u x z) (hw : w ∈ Icc (0:ℝ) 1)
    (hp : Fits2 n m p) (hq : Fits2 n m q) (hr : Fits2 n m r)
    (hpq : p.length = q.length) (hpr : p.length = r.length)
    (h : Every Quad (C.flat n m p) (C.flat n m q) (C.flat n m r)) :
    Every (Good w (fun c => eval c u x)) p q r := by
  induction p generalizing q r with
  | nil =>
    simp [eq_comm (a:=0)] at hpq hpr
    subst q r
    exact .nil
  | cons a p ih =>
    cases q with
    | nil => simp at hpq
    | cons b q =>
    cases r with
    | nil => simp at hpr
    | cons c r =>
    have ha : shape n m a := hp a (by simp)
    have hb : shape n m b := hq b (by simp)
    have hc : shape n m c := hr c (by simp)
    simp only [flat] at h
    have ⟨h₁,h₂⟩ := h.cut (by rw [C.block_length ha,C.block_length hb])
      (by rw [C.block_length ha,C.block_length hc])
    exact .cons (C.block_pos hC hx hw ha hb hc h₁)
      (ih (fun i hi => hp i (by simp [hi])) (fun i hi => hq i (by simp [hi]))
        (fun i hi => hr i (by simp [hi])) (by simpa using hpq) (by simpa using hpr) h₂)

def padT (k : ℕ) (p : T) := p ++ List.replicate (k+1-p.length) []

theorem value_padT (k : ℕ) (p : T) (u x z : ℝ) :
    value (padT k p) u x z = value p u x z := by
  suffices ∀ t, value (p ++ List.replicate t []) u x z = value p u x z by exact this _
  intro t
  induction p with
  | nil => induction t <;> simp_all [List.replicate_succ,value,eval]
  | cons c p ih => simp [value,ih]

theorem mass_padT (k : ℕ) (p : T) : mass (padT k p) = mass p := by
  suffices ∀ t, mass (p ++ List.replicate t []) = mass p by exact this _
  intro t
  induction p with
  | nil => induction t <;> simp_all [List.replicate_succ,mass,total]
  | cons c p ih => simp [mass,ih]

theorem norm_mass (p : T) : norm (p.map total) = mass p := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [norm,abs_of_nonneg (total_nonneg c),ih,mass]

theorem length_padT {k : ℕ} {p : T} (hp : p.length ≤ k+1) :
    (padT k p).length = k+1 := by
  simp only [padT,List.length_append,List.length_replicate]; omega

theorem fits_padT {p : T} {n m : ℕ} (hp : Fits2 n m p) (k : ℕ) :
    Fits2 n m (padT k p) := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact hp _ h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    simp [Fits]

def whole (n m k : ℕ) (p : T) := C.flat n m (transform3 C.h C.i C.j (padT k p))

theorem whole_length {p : T} {n m k : ℕ} (hp : Fits2 n m p) (hl : p.length ≤ k+1) :
    (C.whole n m k p).length = (m+2)*(n+2)*(k+2) := by
  rw [whole,C.flat_length ((fits_padT hp k).transformed _ _ _),length_transform3,length_padT hl]

theorem whole_norm (hC : C.Valid) {p : T} {n m k : ℕ}
    (hp : Fits2 n m p) (hl : p.length ≤ k+1) {M : ℤ} (hM : mass p ≤ M) :
    norm (C.whole n m k p) ≤ M * (C.j+C.j)^(k+1) * C.factor n m := by
  obtain ⟨_,_,_,_,_,_,hh,hhi,hi⟩ := show C.Valid from hC
  have hj : 0 < C.j := by omega
  have hb := (estimate_three C.h C.i C.j (padT k p)).1.trans
    (estimate_bound _ _ _ _ (pair_abs hh hhi hi)).1
  rw [norm_mass,mass_padT,List.length_map,length_padT hl,abs_of_pos hj] at hb
  exact (C.flat_norm hC ((fits_padT hp k).transformed C.h C.i C.j)).trans
    (mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_right hM (by positivity))) (C.factor_pos hC _ _).le)

theorem whole_pos (hC : C.Valid) {p q r : T} {n m k : ℕ} {u x z w : ℝ}
    (hx : C.Holds u x z) (hw : w ∈ Icc (0:ℝ) 1)
    (hp : Fits2 n m p) (hq : Fits2 n m q) (hr : Fits2 n m r)
    (lp : p.length ≤ k+1) (lq : q.length ≤ k+1) (lr : r.length ≤ k+1)
    (h : Every Quad (C.whole n m k p) (C.whole n m k q) (C.whole n m k r)) :
    0 < mix w (value p u x z) (value q u x z) (value r u x z) := by
  have hf := C.flat_pos hC hx hw ((fits_padT hp k).transformed C.h C.i C.j)
    ((fits_padT hq k).transformed _ _ _) ((fits_padT hr k).transformed _ _ _)
    (by simp [length_transform3,length_padT lp,length_padT lq])
    (by simp [length_transform3,length_padT lp,length_padT lr]) h
  obtain ⟨_,_,_,_,_,_,hh,hhi,hi⟩ := hC
  have hj : 0 < C.j := by omega
  have hj' : 0 < (C.j:ℝ) := by exact_mod_cast hj
  obtain ⟨y,s,hy,hs,he,hef⟩ := positive_points hhi hj hx.2.2
  have hp' : transform3 C.h C.i C.j (padT k p) ≠ [] := by
    intro he'; have hl := length_transform3 C.h C.i C.j (padT k p); rw [he'] at hl; simp at hl
  have hs' := folded_pos _ y s _ hy hs he hp' hf
  simp only [folded_hv,hv_transform3 _ _ _ _ _ _ _ _ he hj',hef,length_padT lp,
    length_padT lq,length_padT lr,value_padT] at hs'
  exact unscale_mix (pow_pos hj' _) hs'

end Box
end Spencer.Empirical.Trivariate
