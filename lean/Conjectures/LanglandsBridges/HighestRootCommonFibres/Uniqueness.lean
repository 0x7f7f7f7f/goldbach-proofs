import Conjectures.LanglandsBridges.HighestRootCommonFibres.Scale
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Elementary

/- Uses the E8 lattice and root operators of E8IntegralCartanObstruction
   and the valuation API of E7RegularLegIntegralLattices, both by blhqqqqq
   (Goldbach Proofs, Apache-2.0). -/
noncomputable section
open scoped Classical
namespace HRC
open EIC
open ERL (F Intg tau)

variable {k : Type} [Field k] {l : List I} {u v : Op (F k)} {m n : L}

theorem up_inverse (hu : u ∈ up k l) : ∃ v ∈ up k l, u * v = 1 := by
  unfold up at hu
  induction hu using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨a, ha, hl, z, rfl⟩ := hg
    refine ⟨x a (-z), Submonoid.subset_closure ⟨a, ha, hl, -z, rfl⟩, ?_⟩
    rw [x_add a ha, add_neg_cancel, x_zero]
  | one => exact ⟨1, (up k l).one_mem, one_mul _⟩
  | mul g f _ _ hg hf =>
    obtain ⟨g', hg', he⟩ := hg
    obtain ⟨f', hf', he'⟩ := hf
    refine ⟨f' * g', (up k l).mul_mem hf' hg', ?_⟩
    rw [← mul_assoc, mul_assoc g f f', he', mul_one, he]

theorem up_scale (hu : u ∈ up k l) (a : L) :
    ∃ v ∈ up k l, u * scale k a = scale k a * v := by
  unfold up at hu
  induction hu using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨b, hb, hl, z, rfl⟩ := hg
    refine ⟨x b (tau k ^ ip a b * z),
      Submonoid.subset_closure ⟨b, hb, hl, _, rfl⟩, ?_⟩
    rw [scale_x a hb, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ (ERL.tau_ne k))]
  | one => exact ⟨1, (up k l).one_mem, by rw [one_mul, mul_one]⟩
  | mul g f _ _ hg hf =>
    obtain ⟨g', hg', he⟩ := hg
    obtain ⟨f', hf', he'⟩ := hf
    refine ⟨g' * f', (up k l).mul_mem hg' hf', ?_⟩
    rw [mul_assoc, he', ← mul_assoc, he, mul_assoc]

namespace Triangular

/-- The leading root vector is fixed in the associated graded space.
    If the leading weight is negative the Cartan part has to vanish too. -/
private def Lead (l : List I) (b : L) (w : Space (F k)) : Prop :=
  (ht (weyl l b) < 0 → w.1 = 0) ∧
  (∀ c : L, ht (weyl l b) < ht (weyl l c) → coord w c = 0) ∧
  coord w b = 1

private theorem lead_rv (k : Type) [Field k] (l : List I) {b : L} (hb : Rt b) :
    Lead l b (rv (F k) b) := by
  refine ⟨fun _ => rfl, ?_, by rw [coord_rv _ _ hb, ite_eq_left rfl]⟩
  intro c hc
  by_cases hr : Rt c
  · have hne : c ≠ b := fun he => lt_irrefl _ (by rwa [he] at hc)
    rw [coord_rv _ _ hr, ite_eq_right hne]
  · exact coord_not _ hr

private theorem lead_x {a b : L} (ha : ht (weyl l a) < 0) (z : F k)
    {w : Space (F k)} (hw : Lead l b w) : Lead l b (x a z w) := by
  have ho (h : ht (weyl l b) < 0) : coord w (-a) = 0 :=
    hw.2.1 _ (by rw [weyl_neg, ht_neg]; omega)
  have hf (c : L) (hc : ht (weyl l b) ≤ ht (weyl l c)) :
      coord (x a z w) c = coord w c := by
    by_cases hr : Rt c
    · have hs : coord w (c - a) = 0 :=
        hw.2.1 _ (by rw [sub_eq_add_neg, weyl_add, weyl_neg, ht_add, ht_neg]; omega)
      by_cases he : c = a
      · subst c
        have h := lt_of_le_of_lt hc ha
        rw [sub_self] at hs
        simp [x_apply, coord_rootOp _ _ hr, hw.1 h, ho h, hs]
      · simp [x_apply, coord_rootOp _ _ hr, coord_rv _ _ hr, he, hs]
    · rw [coord_not _ hr, coord_not _ hr]
  refine ⟨?_, fun c hc => (hf c hc.le).trans (hw.2.1 c hc), (hf b le_rfl).trans hw.2.2⟩
  intro h
  funext i
  rw [x_apply, ho h, zero_smul, smul_zero, add_zero]
  change w.1 i + z * -(coord w (-a) * (a i : F k)) = 0
  simp [hw.1 h, ho h]

private theorem up_leading (hu : u ∈ up k l) {b : L} (hb : Rt b) :
    coord (u (rv (F k) b)) b = 1 := by
  suffices Lead l b (u (rv (F k) b)) from this.2.2
  unfold up at hu
  induction hu using Submonoid.closure_induction_left with
  | one => exact lead_rv k l hb
  | mul_left g hg f _ ih =>
    obtain ⟨a, _, ha, z, rfl⟩ := hg
    exact lead_x ha z ih

private theorem test_reg (k : Type) [Field k] (m : L) {b : L} (_hb : Rt b) :
    reg (scale k m ((tau k ^ ip m b) • rv (F k) b)) := by
  apply (reg_scale _ _).mpr
  constructor
  · intro i
    change Intg (tau k ^ ip m b * 0)
    rw [mul_zero]
    exact ERL.intg_zero
  · intro c hc
    rw [coord_smul, coord_rv _ _ hc]
    by_cases h : c = b
    · rw [ite_eq_left h, mul_one, h]
      simpa using ((ERL.exact_tau k).zpow (ip m b)).level
    · rw [ite_eq_right h, mul_zero]
      exact ERL.level_zero _

private theorem compare (hu : u ∈ up k l) (hv : v ∈ up k l)
    (he : same (scale k m * u) (scale k n * v)) {b : L} (hb : Rt b) :
    ip n b ≤ ip m b := by
  obtain ⟨g, hg, h⟩ := up_inverse hu
  let y := tau k ^ ip m b • rv (F k) b
  have hreg : reg ((scale k m * u) (g y)) := by
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp u, h, one_apply_eq_self]
    exact test_reg k m hb
  have hy := (he (g y)).mp hreg
  rw [mul_apply_eq_comp, ← mul_apply_eq_comp v] at hy
  have hc := ((reg_scale _ _).mp hy).2 b hb
  dsimp only [y] at hc
  rw [map_smul, coord_smul, up_leading ((up k l).mul_mem hv hg) hb, mul_one] at hc
  have ht : ERL.Exact (ip m b) (tau k ^ ip m b) := by
    simpa using (ERL.exact_tau k).zpow (ip m b)
  exact ht.ge hc

private theorem roots_separate (h : ∀ b, Rt b → ip m b = ip n b) : m = n := by
  let a := m - n
  have hs : (∑ i, a i • e i) = a := by
    funext j
    simp [Finset.sum_apply, e, mul_ite]
  let f : L →+ ℤ := AddMonoidHom.mk' (ip a) (ip_add_right a)
  have hf : f a = 0 := by
    rw [← hs, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_zsmul]
    have he : f (e i) = 0 := by
      change ip (m - n) (e i) = 0
      rw [ip_sub_left, h _ (rt_e i), sub_self]
    rw [he, smul_zero]
  change ip a a = 0 at hf
  apply sub_eq_zero.mp
  change a = 0
  by_contra hn
  have := norm_pos a hn
  unfold ip at hf
  omega

end Triangular

theorem same_up (hu : u ∈ up k l) (hv : v ∈ up k l)
    (he : same (scale k m * u) (scale k n * v)) : m = n := by
  apply Triangular.roots_separate
  intro b hb
  exact le_antisymm (Triangular.compare hv hu (fun w => (he w).symm) hb)
    (Triangular.compare hu hv he hb)

end HRC
end
