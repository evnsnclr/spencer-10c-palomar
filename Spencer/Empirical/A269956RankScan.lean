module

public import Spencer.Empirical.A269956Model

@[expose] public section

/-! # Scanning the rank and support certificates -/

namespace Spencer.Empirical.A269956.Check
open Spencer.Global.Bivar Spencer.Global.Bivar.Price

structure Cuts where
  lll : List ℤ
  llh : List ℤ
  lhl : List ℤ
  lhh : List ℤ
  hll : List ℤ
  hlh : List ℤ
  hhl : List ℤ
  hhh : List ℤ

structure Slice where
  τ : ℤ
  f : Range
  e : Range
  m : Range
  rows : Rows
  cover : List ℤ
  corners : Cuts

def supported (v : Region) (q : Form) (r : Range) (cuts : List ℤ) : Bool :=
  decide (0 ≤ r.dl ∧ 0 ≤ r.dh) &&
  band v (lower r q) 10000 cuts 0 && band v (upper r q) 10000 cuts 0

def checks (v : Region) (s : Slice) : Bool :=
  decide (-200000 ≤ s.f.lo ∧ s.f.hi ≤ 800000 ∧ s.rows.loss ≤ 1000000*s.τ) &&
  tile v (first s.τ) 0 1 && tile v (second s.τ) 0 1 &&
  supported v pG s.f s.cover &&
  supported v pJ s.e s.cover &&
  supported v pP s.m s.cover

def eight (v : Region) (s : Slice) : Bool :=
  band v (pRank s.τ s.f.lo s.e.lo s.m.lo s.rows) 10000 s.corners.lll 0 &&
  band v (pRank s.τ s.f.lo s.e.lo s.m.hi s.rows) 10000 s.corners.llh 0 &&
  band v (pRank s.τ s.f.lo s.e.hi s.m.lo s.rows) 10000 s.corners.lhl 0 &&
  band v (pRank s.τ s.f.lo s.e.hi s.m.hi s.rows) 10000 s.corners.lhh 0 &&
  band v (pRank s.τ s.f.hi s.e.lo s.m.lo s.rows) 10000 s.corners.hll 0 &&
  band v (pRank s.τ s.f.hi s.e.lo s.m.hi s.rows) 10000 s.corners.hlh 0 &&
  band v (pRank s.τ s.f.hi s.e.hi s.m.lo s.rows) 10000 s.corners.hhl 0 &&
  band v (pRank s.τ s.f.hi s.e.hi s.m.hi s.rows) 10000 s.corners.hhh 0

def check (a b : ℤ) (s : Slice) : Bool :=
  checks ⟨a,b⟩ s && eight ⟨a,b⟩ s

def scan (b : ℤ) (last : Slice) : List (ℤ × Slice) → ℤ → Bool
  | [], a => check a b last
  | (j,s)::js, a => check a j s && scan b last js j

end Spencer.Empirical.A269956.Check
