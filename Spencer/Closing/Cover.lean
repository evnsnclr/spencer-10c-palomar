module

public import Spencer.Closing.Check

@[expose] public section

/-! # Combining independently checked rectangles -/
namespace Spencer.Closing.Check

def Covers (c : Claim) (p : Rect) : Prop := ∀ {x z : ℝ}, p.has x z → holds c x z

theorem checked {c : Claim} {p : Rect} (plan : Plan) (hr : run c plan p = true) :
    Covers c p := fun {_ _} h => sound c plan p hr h

theorem joinX {c : Claim} {p : Rect} (l : Covers c (p.cutX false))
    (r : Covers c (p.cutX true)) : Covers c p :=
  fun {_ _} h => (Rect.hasX h).elim l r

theorem joinZ {c : Claim} {p : Rect} (l : Covers c (p.cutZ false))
    (r : Covers c (p.cutZ true)) : Covers c p :=
  fun {_ _} h => (Rect.hasZ h).elim l r

end Spencer.Closing.Check
