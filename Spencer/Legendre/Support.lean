module

public import Spencer.Legendre.Outside

@[expose] public section

/-! # Local smooth support of the centered family with a free denominator -/

open Set Filter Topology
noncomputable section
namespace Spencer.Legendre
open Global (Jet)
open Global.R295 (VertexRule)

theorem Compact.support {m : Base} {a b l k E : ℝ} {rule : VertexRule}
    (c : Compact m a b l k E rule) : (m.extend b l k).supports := by
  intro x u v hx e
  obtain ⟨f,f',hf,hf',habove,hd,hdd⟩ := c.upper_support (x 0)
  have hp := hx.comp (Eventually.of_forall hd) hdd
  rw [hf'] at hp
  have hu := hx.comp (Eventually.of_forall c.du_cut) (c.ddu_cut (x 0))
  have hh := hx.comp (Eventually.of_forall c.dh_cut) (c.ddh_cut (x 0))
  have hj := hx.comp (Eventually.of_forall c.dj_cut) (c.ddj_cut (x 0))
  have hm := hp.add hj
  refine ⟨fun t => f (x t),hf,hx.continuous.tendsto.eventually habove,
    ⟨_,_,hm⟩,?_,?_⟩
  · have hy := (((hp.sub hu).add (hh.const_mul e)).sub ((hm.const_mul (e^2)).div_const 2))
    exact hy.congr (by unfold Base.dY; ring) (by unfold Base.dY Base.ddY; ring)
  · have hb := hh.sub (hm.mul_const e)
    exact ⟨_,hb.congr (by unfold Base.dB; ring) rfl⟩

end Spencer.Legendre
