import Conjectures.LanglandsBridges.HighestRootCommonFibres.Scale
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Elementary

/- Integrality of root-space operators, adapted from
   E7RegularLegIntegralLattices.Integral by blhqqqqq
   (Goldbach Proofs, Apache-2.0, revision 0432656b9dbf). -/
noncomputable section
open scoped Classical
namespace HRC
open EIC
open ERL (F Intg intg_intCast intg_zero intg_one intg_sum)

variable {k : Type} [Field k] {v w : Space (F k)} {a : L}

theorem reg.zero (k : Type) [Field k] : reg (0 : Space (F k)) := by
  refine ⟨fun _ => intg_zero, ?_⟩
  intro b _
  rw [coord_zero]
  exact intg_zero

theorem reg.add (hv : reg v) (hw : reg w) : reg (v + w) := by
  refine ⟨fun i => (hv.1 i).add (hw.1 i), ?_⟩
  intro b hb
  rw [coord_add]
  exact (hv.2 b hb).add (hw.2 b hb)

theorem reg.sub (hv : reg v) (hw : reg w) : reg (v - w) := by
  refine ⟨fun i => (hv.1 i).sub (hw.1 i), ?_⟩
  intro b hb
  rw [coord_sub]
  exact (hv.2 b hb).sub (hw.2 b hb)

theorem reg.neg (hv : reg v) : reg (-v) := by
  refine ⟨fun i => (hv.1 i).neg, ?_⟩
  intro b hb
  rw [coord_neg]
  exact (hv.2 b hb).neg

theorem reg.smul {z : F k} (hz : Intg z) (hv : reg v) : reg (z • v) := by
  refine ⟨fun i => hz.mul (hv.1 i), ?_⟩
  intro b hb
  rw [coord_smul]
  exact hz.mul (hv.2 b hb)

theorem reg.coord (hv : reg v) (a : L) : Intg (coord v a) := by
  by_cases ha : Rt a
  · exact hv.2 a ha
  · rw [coord_not _ ha]
    exact intg_zero

theorem reg.sum {ι : Type} (s : Finset ι) {g : ι → Space (F k)}
    (h : ∀ i ∈ s, reg (g i)) : reg (∑ i ∈ s, g i) :=
  Finset.sum_induction g reg (fun _ _ => reg.add) (reg.zero k) h

theorem reg.rootOp (hv : reg v) (a : L) : reg (rootOp (F k) a v) := by
  constructor
  · intro i
    exact ((hv.coord (-a)).mul (intg_intCast (a i))).neg
  · intro b hb
    rw [coord_rootOp a v hb]
    apply Intg.add
    · split
      · exact (intg_sum _ (fun i _ => (intg_intCast (ip a (e i))).mul (hv.1 i))).neg
      · exact intg_zero
    · refine Intg.mul ?_ (hv.coord (b - a))
      unfold sign
      split
      · exact intg_one
      · exact intg_one.neg

theorem reg_rv (k : Type) [Field k] (ha : Rt a) : reg (rv (F k) a) := by
  refine ⟨fun _ => intg_zero, ?_⟩
  intro b hb
  by_cases h : b = a
  · rw [h, coord_rv _ _ ha, ite_eq_left rfl]
    exact intg_one
  · rw [coord_rv _ _ hb, ite_eq_right h]
    exact intg_zero

theorem reg_rv_iff (ha : Rt a) (z : F k) : reg (z • rv (F k) a) ↔ Intg z := by
  refine ⟨fun hv => ?_, fun hz => reg.smul hz (reg_rv k ha)⟩
  simpa only [coord_smul, coord_rv _ _ ha, ite_true, mul_one] using hv.2 a ha

def Preserves (g : Op (F k)) := ∀ v, reg (g v) ↔ reg v

theorem compact_one (k : Type) [Field k] : Preserves (1 : Op (F k)) := fun _ => Iff.rfl

theorem Preserves.mul {g h : Op (F k)} (hg : Preserves g) (hh : Preserves h) : Preserves (g * h) :=
  fun v => (hg (h v)).trans (hh v)

private theorem int_x (ha : Rt a) {z : F k} (hz : Intg z) (hv : reg v) :
    reg (x a z v) := by
  rw [x_apply]
  exact (hv.add (reg.smul hz (hv.rootOp a))).add
    (reg.smul (hz.pow 2) (reg.smul (hv.coord (-a)) (reg_rv k ha)))

theorem compact_x (ha : Rt a) {z : F k} (hz : Intg z) : Preserves (x a z) := by
  intro u
  refine ⟨fun hu => ?_, int_x ha hz⟩
  have h := int_x ha hz.neg hu
  rwa [← mul_apply_eq_comp, x_add a ha, neg_add_cancel, x_zero, one_apply_eq_self] at h

theorem preserves_Kgrp {g : Op (F k)} (hg : g ∈ Kgrp k) : Preserves g := by
  unfold Kgrp at hg
  induction hg using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨a,ha,z,hz,rfl⟩ := h
    exact compact_x ha hz
  | one => exact compact_one k
  | mul g h _ _ ig ih => exact ig.mul ih

theorem same_Kgrp {g : Op (F k)} (hg : g ∈ Kgrp k) (f : Op (F k)) : same (g * f) f :=
  fun v => preserves_Kgrp hg (f v)

theorem same.symm {f g : Op (F k)} (h : same f g) : same g f := fun v => (h v).symm

theorem same.trans {f g u : Op (F k)} (h : same f g) (h' : same g u) : same f u :=
  fun v => (h v).trans (h' v)

end HRC
