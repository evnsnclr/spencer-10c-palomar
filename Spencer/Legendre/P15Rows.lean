module

public import Spencer.Legendre.P15Data
public import Spencer.Closing.Signs
public import Spencer.Global.BivarOps

@[expose] public section

/-! # Integer polynomial expressions for the signed margins -/
namespace Spencer.Legendre.P15
open Spencer.Closing
open Global.Bivar Check Signs

def pen : ℕ := 10000000000000000
def uen : ℕ := 9249052848050474122458919975183860556472224320100000000000000000000000000000000

def curve (p : U) (den : ℕ) (h : 0 < den) : Form :=
  Form.input (liftX p) den h

def ev : Form := Form.input [[-17,34]] 200 (by decide)
def half : Form := Form.input [[1]] 2 (by decide)
def base : Form := one-ev*ev*half
def tv : Form := curve [253,847] 200 (by decide)

def p₀ : Form := curve pnum pen (by decide)
def p₁ : Form := curve (uscale 200 (ud pnum)) (pen*847) (by decide)
def p₂ : Form := curve (uscale 40000 (ud (ud pnum))) (pen*847^2) (by decide)
def u₀ : Form := curve unum uen (by decide)
def u₁ : Form := curve (uscale 200 (ud unum)) (uen*847) (by decide)
def u₂ : Form := curve (uscale 40000 (ud (ud unum))) (uen*847^2) (by decide)

def h₀ : Form := curve hnum uen (by decide)
def h₁ : Form := curve (uscale 200 (ud hnum)) (uen*847) (by decide)
def h₂ : Form := curve (uscale 40000 (ud (ud hnum))) (uen*847^2) (by decide)

def j₀ : Form := curve jnum uen (by decide)
def j₁ : Form := curve (uscale 200 (ud jnum)) (uen*847) (by decide)
def j₂ : Form := curve (uscale 40000 (ud (ud jnum))) (uen*847^2) (by decide)

structure Inputs where
  t : Form
  p : Form
  p' : Form
  p'' : Form
  u : Form
  u' : Form
  u'' : Form
  h : Form
  h' : Form
  h'' : Form
  j : Form
  j' : Form
  j'' : Form

def left : Inputs := ⟨tv,p₀,p₁,p₂,u₀,u₁,u₂,h₀,h₁,h₂,j₀,j₁,j₂⟩

namespace Inputs
variable (p : Inputs)
def J := p.p+p.j
def Y := p.p-p.u+ev*p.h-ev*ev*p.J*half
def Y' := p.p'-p.u'+ev*p.h'-ev*ev*(p.p'+p.j')*half
def Y'' := p.p''-p.u''+ev*p.h''-ev*ev*(p.p''+p.j'')*half
def B := p.h-p.J*ev
def B' := p.h'-(p.p'+p.j')*ev
def vals : Values Form := ⟨p.Y,-p.t*p.Y'-two*p.Y,p.Y'',p.B⟩
def R := (p.B'*base+ev*p.Y')*(p.B'*base+ev*p.Y')
def H := p.R+base*base*p.Y''*p.J
end Inputs

def right : Values Form :=
  ⟨p₀*base,(-tv*p₁-two*p₀)*base,p₂*base,-p₀*ev⟩

def drop (p : U) : U := [p.headD 0]
def fixed : Inputs :=
  ⟨curve [253] 200 (by decide),
   curve (drop pnum) pen (by decide),
   curve (drop (uscale 200 (ud pnum))) (pen*847) (by decide),one,
   curve (drop unum) uen (by decide),
   curve (drop (uscale 200 (ud unum))) (uen*847) (by decide),one,
   curve (drop hnum) uen (by decide),
   curve (drop (uscale 200 (ud hnum))) (uen*847) (by decide),one,
   curve (drop jnum) uen (by decide),
   curve (drop (uscale 200 (ud jnum))) (uen*847) (by decide),one⟩

def kb : Form := Form.input [[(432544 * 55 - 2000000)]] 1000000 (by decide)
def kk : Form := Form.input [[432544^2]] 10000000000 (by decide)
def tail : Values Form := ⟨base,kb*base,kk*base,-ev⟩

def leftRect : Rect := ⟨0,223,847,0,1,1⟩
def rightRect : Rect := ⟨223,847,847,0,1,1⟩
def unitRect : Rect := ⟨0,1,1,0,1,1⟩

def leftShape : Claim := [[left.vals.S,left.vals.W]]
def rightShape : Claim := [[right.S,right.W]]

end Spencer.Legendre.P15
