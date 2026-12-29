import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Common
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Groups
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Valuation
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Torus

noncomputable section
open scoped Classical
namespace ERL

variable {k : Type} [Field k] {v w : Space (F k)} {a : L}

theorem Integral.zero (k : Type) [Field k] : Integral (0 : Space (F k)) := by
  refine ⟨fun _ => intg_zero, ?_⟩
  intro b _
  rw [coord_zero]
  exact intg_zero

theorem Integral.add (hv : Integral v) (hw : Integral w) : Integral (v + w) := by
  refine ⟨fun i => (hv.1 i).add (hw.1 i), ?_⟩
  intro b hb
  rw [coord_add]
  exact (hv.2 b hb).add (hw.2 b hb)

theorem Integral.sub (hv : Integral v) (hw : Integral w) : Integral (v - w) := by
  refine ⟨fun i => (hv.1 i).sub (hw.1 i), ?_⟩
  intro b hb
  rw [coord_sub]
  exact (hv.2 b hb).sub (hw.2 b hb)

theorem Integral.neg (hv : Integral v) : Integral (-v) := by
  refine ⟨fun i => (hv.1 i).neg, ?_⟩
  intro b hb
  rw [coord_neg]
  exact (hv.2 b hb).neg

theorem Integral.smul {z : F k} (hz : Intg z) (hv : Integral v) : Integral (z • v) := by
  refine ⟨fun i => hz.mul (hv.1 i), ?_⟩
  intro b hb
  rw [coord_smul]
  exact hz.mul (hv.2 b hb)

theorem Integral.coord (hv : Integral v) (a : L) : Intg (coord v a) := by
  by_cases ha : Rt a
  · exact hv.2 a ha
  · rw [coord_not _ ha]
    exact intg_zero

theorem Integral.sum {ι : Type} (s : Finset ι) {g : ι → Space (F k)}
    (h : ∀ i ∈ s, Integral (g i)) : Integral (∑ i ∈ s, g i) :=
  Finset.sum_induction g Integral (fun _ _ => Integral.add) (Integral.zero k) h

theorem Integral.rootOp (hv : Integral v) (a : L) : Integral (rootOp (F k) a v) := by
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

theorem integral_rv (k : Type) [Field k] (ha : Rt a) : Integral (rv (F k) a) := by
  refine ⟨fun _ => intg_zero, ?_⟩
  intro b hb
  by_cases h : b = a
  · rw [h, coord_rv _ _ ha, ite_eq_left rfl]
    exact intg_one
  · rw [coord_rv _ _ hb, ite_eq_right h]
    exact intg_zero

theorem integral_rv_iff (ha : Rt a) (z : F k) : Integral (z • rv (F k) a) ↔ Intg z := by
  refine ⟨fun hv => ?_, fun hz => Integral.smul hz (integral_rv k ha)⟩
  simpa only [coord_smul, coord_rv _ _ ha, ite_true, mul_one] using hv.2 a ha

theorem compact_one (k : Type) [Field k] : Compact (1 : Op (F k)) := fun _ => Iff.rfl

theorem Compact.mul {g h : Op (F k)} (hg : Compact g) (hh : Compact h) : Compact (g * h) :=
  fun v => (hg (h v)).trans (hh v)

private theorem int_x (ha : Rt a) {z : F k} (hz : Intg z) (hv : Integral v) :
    Integral (x a z v) := by
  rw [x_apply]
  exact (hv.add (Integral.smul hz (hv.rootOp a))).add
    (Integral.smul (hz.pow 2) (Integral.smul (hv.coord (-a)) (integral_rv k ha)))

theorem compact_x (ha : Rt a) {z : F k} (hz : Intg z) : Compact (x a z) := by
  intro u
  refine ⟨fun hu => ?_, int_x ha hz⟩
  have h := int_x ha hz.neg hu
  rwa [← mul_apply_eq_comp, x_add a ha, neg_add_cancel, x_zero, one_apply_eq_self] at h

private theorem int_tor (a : L) {z : F k} (hz : Exact 0 z) (hv : Integral v) :
    Integral (tor a z v) := by
  refine ⟨hv.1, ?_⟩
  intro b hb
  rw [coord_tor]
  exact ((hz.zpow (ip a b)).intg_iff.mpr (by simp)).mul (hv.2 b hb)

theorem compact_tor (a : L) {z : F k} (hz : Exact 0 z) : Compact (tor a z) := by
  intro u
  refine ⟨fun hu => ?_, int_tor a hz⟩
  have hi : Exact 0 z⁻¹ := by simpa only [neg_zero] using hz.inv
  have h := int_tor a hi hu
  rwa [← mul_apply_eq_comp, tor_mul a hi.ne hz.ne, inv_mul_cancel₀ hz.ne, tor_one,
    one_apply_eq_self] at h

theorem compact_rep (ha : Rt a) {z : F k} (hz : Exact 0 z) : Compact (rep a z) := by
  have hc := compact_x ha (hz.intg_iff.mpr le_rfl)
  exact (hc.mul (compact_x (rt_neg ha) (hz.inv.intg_iff.mpr (by simp)))).mul hc

theorem coord_dil (m : L) (v : Space (F k)) (b : L) :
    coord (dil k m v) b = tau k ^ (-ip m b) * coord v b := by
  rw [dil, coord_tor, ip_neg_left]

theorem integral_dil (m : L) (v : Space (F k)) :
    Integral (dil k m v) ↔ (∀ i, Intg (v.1 i)) ∧ ∀ b, Rt b → Level (ip m b) (coord v b) := by
  simp only [Integral, coord_dil, Level]
  rfl

theorem dil_x (m : L) (ha : Rt a) (z : F k) :
    dil k m * x a z = x a (tau k ^ (-ip m a) * z) * dil k m := by
  rw [dil, tor_x (-m) (tau_ne k) ha, ip_neg_left]

theorem dil_add (k : Type) [Field k] (a b : L) : dil k (a + b) = dil k a * dil k b := by
  rw [dil, neg_add, tor_add _ _ (tau_ne k)]
  rfl

theorem dil_zero (k : Type) [Field k] : dil k 0 = 1 := by
  rw [dil, neg_zero, tor_zero]

end ERL
