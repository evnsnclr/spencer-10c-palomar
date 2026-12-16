module

public import Spencer.Global.BivarPackedOuterShape
public import Spencer.Global.BivarPacked

@[expose] public section

/-!
# Packed verification of the outer homogeneous transform

Pack every inner row at the same integer radix. The outer transform then
reduces to a single univariate transform. An independent bound on the sum
of absolute coefficients, together with the row-width invariant, recovers
the exact integer table from its packed values.
-/
namespace Spencer.Global.Bivar.Packed

def total : B → ℤ
  | [] => 0
  | c :: p => norm c + total p

theorem total_nonneg (p : B) : 0 ≤ total p := by
  induction p with
  | nil => simp [total]
  | cons c p ih => exact add_nonneg (norm_nonneg c) ih

theorem total_add (p q : B) : total (add p q) ≤ total p + total q := by
  induction p generalizing q with
  | nil => simp [total,add]
  | cons c p ih =>
    cases q with
    | nil => simp [total,add]
    | cons e q =>
      rw [add,total,total,total]
      linarith only [norm_add c e,ih q]

theorem total_scale (a : ℤ) (p : B) : total (scale a p) = |a| * total p := by
  induction p with
  | nil => simp [total,scale]
  | cons c p ih =>
    change norm (uscale a c) + total (scale a p) = _
    rw [norm_scale,ih,total,mul_add]

theorem total_append (p : B) : total (p ++ [[]]) = total p := by
  induction p <;> simp [total,norm, *]

theorem total_lin (a b : ℤ) (p : B) : total (lin a b p) ≤ (|a| + |b|)*total p := by
  refine (total_add _ _).trans ?_
  rw [total,total_scale,total_scale,total_append]
  simp [norm,add_mul]

theorem times_aux (a : ℤ) (u : U) : umul [a] u = uadd (uscale a u) [0] := by
  simp [umul]

theorem norm_times {p : B} (hp : Sized 1 p) (u : U) :
    total (times p u) ≤ norm u * total p := by
  induction p with
  | nil => simp [times,total]
  | cons c p ih =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hp c (by simp))
    change norm (umul [a] u) + total (times p u) ≤ _
    rw [times_aux,total,mul_add]
    refine add_le_add ((norm_add _ _).trans ?_) (ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)))
    simp [norm_scale,norm,mul_comm]

theorem estimate_outer (a b d : ℤ) (p : B) :
    total (bern a b d p) ≤ (estimate a b d (p.map norm)).1 ∧
    total (denpow d p.length) ≤ (estimate a b d (p.map norm)).2 := by
  induction p with
  | nil => simp [bern,total,norm,denpow,estimate]
  | cons c p ih =>
    have hw := (total_lin d d (denpow d p.length)).trans
      (mul_le_mul_of_nonneg_left ih.2 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    simp only [List.map_cons,List.length_cons,estimate,abs_of_nonneg (norm_nonneg c)]
    refine ⟨(total_add _ _).trans (add_le_add ?_ ?_),hw⟩
    · exact (norm_times (size_denpow d (p.length+1)) c).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg c))
    · exact (total_lin a b _).trans
        (mul_le_mul_of_nonneg_left ih.1 (add_nonneg (abs_nonneg _) (abs_nonneg _)))

def pack (r : ℤ) (p : B) : U := p.map (encode r)

theorem pack_add (r : ℤ) (p q : B) :
    pack r (add p q) = uadd (pack r p) (pack r q) := by
  induction p generalizing q with
  | nil => rfl
  | cons c p ih =>
    cases q with
    | nil => rfl
    | cons e q =>
      change encode r (uadd c e) :: pack r (add p q) = _ :: _
      rw [encode_add,ih]; rfl

theorem pack_scale (a r : ℤ) (p : B) :
    pack r (scale a p) = uscale a (pack r p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change encode r (uscale a c) :: pack r (scale a p) = _ :: _
    rw [encode_scale,ih]; rfl

theorem pack_lin (a b r : ℤ) (p : B) :
    pack r (lin a b p) = ulin a b (pack r p) := by
  rw [lin,pack_add,pack_scale]
  change uadd _ (0 :: pack r (scale b p)) = _
  rw [pack_scale]
  simp [pack,ulin,encode]

theorem pack_times {p : B} (r : ℤ) (hp : Sized 1 p) (u : U) :
    pack r (times p u) = uscale (encode r u) (pack r p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hp c (by simp))
    change encode r (umul [a] u) :: pack r (times p u) = _ :: _
    rw [times_aux,encode_add,encode_scale,ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))]
    simp [encode,mul_comm,uscale,pack]

theorem pack_bern (a b d r : ℤ) (p : B) :
    fastAux a b d (pack r p) =
      (pack r (bern a b d p),pack r (denpow d p.length)) := by
  induction p with
  | nil => simp [fastAux,pack,bern,denpow,encode]
  | cons c p ih =>
    change fastAux a b d (encode r c :: pack r p) = _
    rw [fastAux,ih,bern,pack_add,pack_times _ (size_denpow d _),pack_lin]
    simp only [List.length_cons,denpow,pack_lin]

theorem encode_inj (r : ℤ) (p q : U) (h : norm p + norm q < r)
    (hl : p.length = q.length) (he : encode r p = encode r q) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons c p ih =>
    cases q with
    | nil => simp at hl
    | cons e q =>
      rw [norm,norm] at h
      rw [encode,encode] at he
      have htail : norm p + norm q < r := by linarith [abs_nonneg c,abs_nonneg e]
      have hr : 0 < r := by linarith [norm_nonneg p,norm_nonneg q]
      have heq : encode r p = encode r q := by
        have hc := le_abs_self c
        have hc' := neg_le_abs c
        have hd := le_abs_self e
        have hd' := neg_le_abs e
        have hp := norm_nonneg p
        have hq := norm_nonneg q
        rcases lt_trichotomy (encode r p) (encode r q) with hh|hh|hh
        · have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hh) hr.le
          linarith
        · exact hh
        · have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hh) hr.le
          linarith
      rw [heq] at he
      exact congrArg₂ List.cons (add_right_cancel he) (ih q htail (Nat.succ.inj hl) heq)

theorem pack_inj (r : ℤ) (p q : B) (h : total p + total q < r) (m : ℕ)
    (hp : Sized m p) (hq : Sized m q) (he : pack r p = pack r q) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp [pack] at *
  | cons c p ih =>
    cases q with
    | nil => simp [pack] at he
    | cons e q =>
      rw [total,total] at h
      simp only [Sized,List.forall_mem_cons] at hp hq
      change encode r c :: pack r p = encode r e :: pack r q at he
      obtain ⟨hc,he⟩ := List.cons.inj he
      exact congrArg₂ List.cons
        (encode_inj r c e (by linarith only [h,total_nonneg p,total_nonneg q]) (hp.1.trans hq.1.symm) hc)
        (ih q (by linarith only [h,norm_nonneg c,norm_nonneg e]) hp.2 hq.2 he)

def packed_bern (a b d radix : ℤ) (p q : B) : Bool :=
  decide ((estimate a b d (p.map norm)).1 + total q < radix) &&
    q.all (fun c => decide (c.length = width p)) &&
    decide ((fastAux a b d (pack radix p)).1 = pack radix q)

theorem packed_bern_sound (a b d radix : ℤ) (p q : B)
    (hc : packed_bern a b d radix p q = true) :
    bern a b d p = q := by
  simp only [packed_bern,Bool.and_eq_true,decide_eq_true_eq,pack_bern] at hc
  exact pack_inj radix _ _ (lt_of_le_of_lt (add_le_add_left (estimate_outer a b d p).1 _) hc.1.1)
    _ (size_bern a b d p) (fun c h => of_decide_eq_true (List.all_eq_true.mp hc.1.2 c h)) hc.2

end Spencer.Global.Bivar.Packed
