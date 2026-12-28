import Conjectures.TriangleLogSaving.Rv01.DiskZero
import Conjectures.TriangleLogSaving.Rv01.CharRule

noncomputable section
namespace TriangleRv01
open Circle Low

namespace Circle.Scene
variable {c : Case} (s : Scene c)

theorem control (hm : ∀ m : Modes c, m.Controlled) (hx : 2 * Real.exp 2 ≤ c.b.x) :
    c.Extension (c.charGap s.a.e.twist s.z s.w s.u s.v) := by
  have hi : c.adjacent c.p := Or.inl rfl
  have hj : c.adjacent (c.p-1) := Or.inr rfl
  refine ⟨fun z => s.extension c.p z - s.extension (c.p-1) z,?_,?_,?_,?_,?_⟩
  · intro t
    rw [Case.charGap,s.extension_real,s.extension_real]
  · exact fun z => ((s.extension_der c.p z).sub (s.extension_der (c.p-1) z)).differentiableAt
  · exact sub_eq_zero.mpr s.extension_zero
  · exact ((s.derivative_zero hi).sub (s.derivative_zero hj)).deriv.trans (sub_zero _)
  intro z hz
  rw [Metric.mem_sphere,dist_zero_right] at hz
  refine (norm_sub_le _ _).trans ((add_le_add (s.extension_bound hm hi hz)
    (s.extension_bound hm hj hz)).trans ?_)
  rw [← two_mul]
  exact hx.trans (c.b.w1.symm.le.trans (c.b.le (by decide)))

end Circle.Scene

theorem disk (e : EnergyGoal) : DiskGoal := by
  refine ((e.and (room 0)).and (EventuallyFor.base (max 1000 (2*Real.exp 2)))).imp ?_
  rintro c hc ⟨⟨hm,⟨d,_⟩⟩,hx⟩ j hj t z hz w hw u v hu hv
  let g : Setup c :=
    ⟨hc,Osc.peak c.t (c.E/c.K) j,c.p-1,Or.inr rfl,t,0,⟨le_rfl,by norm_num⟩⟩
  let a : Plan c := ⟨g,rfl,(max_le_iff.mp hx).1,d⟩
  let s : Scene c :=
    ⟨a,z,w,u,v,fit_at a hj rfl hz hu,fit_at a hj rfl hw hv⟩
  exact s.control hm (max_le_iff.mp hx).2

end TriangleRv01
end
