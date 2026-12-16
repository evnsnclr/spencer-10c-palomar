module

public import Spencer.Empirical.TrivariateTree
public import Spencer.Empirical.TrivariateBern

@[expose] public section

/-! # Positive mixtures of Bernstein controls -/
namespace Spencer.Empirical.Trivariate
open Set Spencer.Global Spencer.Global.Bivar Spencer.Global.Bivar.Packed

variable {α : Type} {P : α → α → α → Prop} {p q r : List α}

theorem Every.lengths (h : Every P p q r) :
    p.length = q.length ∧ p.length = r.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons a b ih => simp [← ih.1,← ih.2]

theorem Every.pull_map {β : Type} {f : α → β} {Q : β → β → β → Prop}
    (h : Every Q (p.map f) (q.map f) (r.map f))
    (hb : ∀ a b c, Q (f a) (f b) (f c) → P a b c) : Every P p q r := by
  induction p generalizing q r with
  | nil =>
    have ⟨h₁,h₂⟩ := h.lengths
    simp [eq_comm (a:=0)] at h₁ h₂
    subst q r
    exact .nil
  | cons a p ih =>
    cases q <;> cases r <;> cases h
    rename_i h hs
    exact .cons (hb _ _ _ h) (ih hs)

noncomputable def mix (w a b c : ℝ) := (1-w)^2*a+(1-w)*w*b+w^2*c
noncomputable def folded (f : α → ℝ) (x y : ℝ) : List α → ℝ
  | [] => 0
  | a :: t => f a*y^t.length+x*folded f x y t

def Good (w : ℝ) (f : α → ℝ) (a b c : α) := 0 < mix w (f a) (f b) (f c)

theorem folded_pos (f : α → ℝ) (x y w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y=1) (hp : p ≠ [])
    (h : Every (Good w f) p q r) :
    0 < mix w (folded f x y p) (folded f x y q) (folded f x y r) := by
  induction h with
  | nil => exact (hp rfl).elim
  | @cons a b c p q r ha h ih =>
    have ⟨hpq,hpr⟩ := h.lengths
    rw [folded,folded,folded,← hpq,← hpr]
    show 0 < _
    have hl : mix w (f a * y^p.length+x*folded f x y p)
        (f b * y^p.length+x*folded f x y q) (f c * y^p.length+x*folded f x y r) =
      mix w (f a) (f b) (f c)*y^p.length +
        x*mix w (folded f x y p) (folded f x y q) (folded f x y r) := by unfold mix; ring
    rw [hl]
    unfold Good at ha
    by_cases hn : p=[]
    · simp [hn,eq_comm (a:=0)] at hpq hpr
      subst p q r
      simpa [folded,mix] using ha
    specialize ih hn
    rcases hx.eq_or_lt with h0|h0
    · have hy' : y=1 := by linarith
      simpa [← h0,hy'] using ha
    · positivity

theorem folded_hom (p : B) (x y z : ℝ) :
    folded (fun c => ueval c z) x y p = Bivar.hom p x y z := by
  induction p <;> simp [folded,Bivar.hom, *]

theorem folded_hv (p : T) (x y u z : ℝ) :
    folded (fun c => eval c u z) x y p = hv p x y u z := by
  induction p <;> simp [folded,hv, *]

theorem positive_points {a b d : ℤ} {x : ℝ}
    (hab : a < b) (hd : 0 < d) (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d)) :
    ∃ y w : ℝ, 0 ≤ y ∧ 0 ≤ w ∧ y+w=1 ∧ (a*w+b*y)/d = x := by
  have hab' : 0 < ((b:ℝ)-a) := sub_pos.mpr (by exact_mod_cast hab)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let y := (x*d-a) / ((b:ℝ)-a)
  let w := (b-x*d) / ((b:ℝ)-a)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd').mp hx.1)) hab'.le
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd').mp hx.2)) hab'.le
  exact ⟨y,w,hy,hw,by unfold y w; field_simp; ring,by unfold y w; field_simp; ring⟩

theorem unscale_mix {d w a b c : ℝ} (hd : 0 < d)
    (h : 0 < mix w (d*a) (d*b) (d*c)) : 0 < mix w a b c := by
  apply pos_of_mul_pos_right _ hd.le
  rw [show d * mix w a b c = mix w (d*a) (d*b) (d*c) by unfold mix; ring]
  exact h

theorem bern_pos {a b d : ℤ} {p q r : B} {x z w : ℝ}
    (hab : a < b) (hd : 0 < d) (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d))
    (h : Every (Good w (fun c => ueval c z)) (bern a b d p) (bern a b d q) (bern a b d r)) :
    0 < mix w (eval p x z) (eval q x z) (eval r x z) := by
  have hp : bern a b d p ≠ [] := by
    intro he; have hl := length_bern a b d p; rw [he] at hl; simp at hl
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨y,s,hy,hs,he,hef⟩ := positive_points hab hd hx
  have ⟨hpq,hpr⟩ := h.lengths
  simp only [length_bern,Nat.succ.injEq] at hpq hpr
  have hs' := folded_pos _ y s _ hy hs he hp h
  simp only [folded_hom,hom_bern _ _ _ _ _ _ _ he hd',hef,← hpq,←hpr] at hs'
  exact unscale_mix (pow_pos hd' p.length) hs'

theorem fast_pos₃ {a b d : ℤ} {p q r : U} {x w : ℝ}
    (hab : a < b) (hd : 0 < d) (hx : x ∈ Icc ((a:ℝ)/d) ((b:ℝ)/d))
    (hw : w ∈ Icc (0:ℝ) 1)
    (h : Every Quad (fastAux a b d p).1 (fastAux a b d q).1 (fastAux a b d r).1) :
    Good w (fun c => ueval c x) p q r := by
  unfold Good
  dsimp only
  rw [← eval_liftX p _ 0, ← eval_liftX q _ 0, ← eval_liftX r _ 0]
  apply bern_pos hab hd hx
  simp only [fastAux_eq,project] at h
  apply h.pull_map
  intro u v w' hu
  unfold Good
  simp only [ueval_zero]
  exact hu.pos _ hw

theorem columns_pos {e f g : ℤ} {m : ℕ} {p q r : B} {z w : ℝ}
    (hef : e < f) (hg : 0 < g) (hz : z ∈ Icc ((e:ℝ)/g) ((f:ℝ)/g))
    (hw : w ∈ Icc (0:ℝ) 1)
    (hp : Fits m p) (hq : Fits m q) (hr : Fits m r)
    (hpq : p.length = q.length) (hpr : p.length = r.length)
    (h : Every Quad (columns e f g m p) (columns e f g m q) (columns e f g m r)) :
    Every (Good w (fun c => ueval c z)) p q r := by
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
    have ha := hp a (by simp)
    have hb := hq b (by simp)
    have hc := hr c (by simp)
    simp only [columns] at h
    have ⟨h₁,h₂⟩ := h.cut (by rw [length_col _ _ _ ha,length_col _ _ _ hb])
      (by rw [length_col _ _ _ ha,length_col _ _ _ hc])
    constructor
    · have h₃ := fast_pos₃ hef hg hz hw h₁
      unfold Good at *
      simpa only [eval_pad] using h₃
    · exact ih (fun u hu => hp u (by simp [hu])) (fun u hu => hq u (by simp [hu]))
        (fun u hu => hr u (by simp [hu])) (by simpa using hpq) (by simpa using hpr) h₂

end Spencer.Empirical.Trivariate
