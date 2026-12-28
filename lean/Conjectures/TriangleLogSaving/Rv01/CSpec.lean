import Conjectures.TriangleLogSaving.Rv01.COrder
import Conjectures.TriangleLogSaving.Rv01.CSharp

noncomputable section
namespace TriangleRv01.Low.Setup.Fit
open Osc Complex
open PrimeRows (X)
variable {c : Case} {e : Setup c} {d : Room c} {x : Point c}
variable (h : e.Fit d x) (hs : Stock d) (sv : c.SieveLaw)

include hs sv h in
lemma derivative {z : ℂ} (hz : Site c.K e.center z) :
    Mom (law c.K) 4 (fun y => deriv (e.subject x y) z)
      ((e.grid d sv).fieldRate * Real.log c.K) :=
  (e.ready d sv hs.fund.toRich).deriv_bound (wing := e.wing x)
    (hs.remainder _ hz.touch true) hs.khin
    (fun {_} hr {_} hw => h.wing_bd hz hr hw true)
    (fun y => e.break_eq x y d sv hz.touch.inner.zone true)

def spec (h : e.Fit d x) (hs : Stock d) (sv : c.SieveLaw) : Rising.Spec c.K where
  g := e.grid d sv
  c := e.center
  d := e.theta x
  target := depth c
  η := e.eta
  eta_norm := e.eta_norm
  C := e.mainAt x
  D := e.slopeAt x
  main_le j := (h.main.full_le (slide_bd c j)).val.trans (d.b.le (by decide))
  D_le j := (h.main.full_le (slide_bd c j)).first.trans (d.b.le (by decide))
  local_two j k _ := (slide_two d h.main j k).trans
    (add_le_add (mul_le_mul_of_nonneg_right
      (d.b.le (by decide : (22:ℤ) ≤ 1000)) (sq_nonneg _)) le_rfl)
  guard j hj r hr := by
    apply h.guard hs.toLarge (slide_bd c j)
    rw [slide_eq d hj]
    exact hr
  upperTag := e.tag x
  tag_bound := h.tag_bound
  tag_lip := h.tag_lip
  support := Low.support c
  coeff := e.coeff x
  basic := fun {j} _ {_} hr hu {_ _} => h.basic (e.grid d sv) j hr hu
  sharp := fun {j} _ {_} hr hu {_ _} => h.sharp (e.grid d sv) j hr hu
  top := fun {j} _ {_} hr {_ _} => h.top (e.grid d sv) j hr
  wing := e.wing x
  wing_le := fun {_} hz {_} hr {_} hw => h.wing_bd hz hr hw
  flat := fun {p} hp {_} hj r hr => e.flat x d (e.grid d sv) p hp hj hr
  subject := e.subject x
  pack := fun {_} hj => e.packed x d sv hj
  table := fun {_} hj => e.tabulate x d hj
  patches z := ⟨e.exposure x d sv z,gain_mass sv⟩
  continuous := fun {_} hz => e.see_ct x d sv hz.touch.inner.zone
  slope := fun {_} hz => h.derivative hs sv hz
  split := fun {_} hz k y => e.break_eq x y d sv hz.touch.inner.zone k

lemma armed : Rising.Armed (h.spec hs sv) c.b :=
  ⟨e.ready d sv hs.fund.toRich,hs.remainder⟩

end TriangleRv01.Low.Setup.Fit
