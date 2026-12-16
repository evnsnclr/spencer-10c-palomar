module

public import Spencer.Empirical.A269956ShiftData
public import Spencer.Global.BivarPriceModel

@[expose] public section

/-! # Scaled polynomials for the centered rank and support checks -/

namespace Spencer.Empirical.A269956.Check
open Spencer.Global.Bivar Spencer.Global.Bivar.Price

def pV : Curve := ⟨[545931497,2404068503],10000000000,by decide⟩
def pU : Curve := ⟨[0,1],1,by decide⟩
def pZ : Form := Form.input [[0,1]] 1 (by decide)
def pR : Form := Form.input [[200]] 59 (by decide)
def pS : Form := Form.input (zzero σnum) 100000000000000 (by decide)
def pSp : Form := Form.input (zzero (dx σnum)) 24040685030000 (by decide)
def pH : Form := Form.input hnum 100000000000000 (by decide)
def pHz : Form := Form.input (dz hnum) 100000000000000 (by decide)
def pHzz : Form := Form.input (dz (dz hnum)) 100000000000000 (by decide)
def pG : Form := Form.input gnum 100000000000000 (by decide)
def pGz : Form := Form.input (dz gnum) 100000000000000 (by decide)
def pGzz : Form := Form.input (dz (dz gnum)) 100000000000000 (by decide)
def pJ : Form := Form.input jnum 100000000000000 (by decide)
def pJz : Form := Form.input (dz jnum) 100000000000000 (by decide)
def pJzz : Form := Form.input (dz (dz jnum)) 100000000000000 (by decide)
def pP : Form := Form.input pnum 100000000000000 (by decide)
def pPz : Form := Form.input (dz pnum) 100000000000000 (by decide)
def pPzz : Form := Form.input (dz (dz pnum)) 100000000000000 (by decide)

def small (n : ℤ) : Form := Form.input [[n]] 1000000 (by decide)
noncomputable def unit (n : ℤ) : ℝ := n / 1000000

structure Range where
  lo : ℤ
  hi : ℤ
  dl : ℤ
  dh : ℤ

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  y : ℤ

structure Rows where
  x : Row
  y : Row
  z : Row

def Rows.loss (p : Rows) : ℤ :=
  (1000000-p.x.a)^2 + p.x.b^2 + p.x.c^2 +
  (p.y.a^2 + (1000000-p.y.b)^2 + p.y.c^2) +
  (p.z.a^2 + p.z.b^2 + (1000000-p.z.c)^2)

def pBudget (τ : ℤ) (p : Rows) : Form :=
  Form.input [[1000000*τ-p.loss]] 1000000000000 (by decide)

def first (τ : ℤ) :=
  (pR - Form.scalar 1) * pV.form * pSp - pS - small τ
def second (τ : ℤ) :=
  (Form.scalar 1 - pS) * pR - Form.scalar 1 - small τ

def lower (r : Range) (q : Form) :=
  q - small r.lo + small r.dl * (pH - pV.form)
def upper (r : Range) (q : Form) :=
  small r.hi - q + small r.dh * (pH - pV.form)

def pSlope (f e m : ℤ) :=
  pHz + pU.form * (small f * pGz + small e * pJz + small m * pPz)
def pCurv (f e m : ℤ) :=
  pSlope f e m + Form.scalar 2 * pZ *
    (pHzz + pU.form * (small f * pGzz + small e * pJzz + small m * pPzz))

def Row.sq (r : Row) (s : Form) : Form :=
  let t := small r.a * pGz + small r.b * pJz + small r.c * pPz - small r.y * s
  t * t

def pRank (τ f e m : ℤ) (P : Rows) :=
  let s := pSlope f e m
  pBudget τ P * pCurv f e m -
    Form.scalar 2 * pU.form * pZ * (P.x.sq s + P.y.sq s + P.z.sq s)

end Spencer.Empirical.A269956.Check
