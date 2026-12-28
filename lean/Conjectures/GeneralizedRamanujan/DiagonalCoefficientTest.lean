import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.GlobalPeriodToLocalGeneric


section

namespace DG
open MeasureTheory MeasureTheory.Measure

theorem shift {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] [μ.InnerRegular] (a b : H) {f : H → ℝ}
    {p : ENNReal} (hf : MemLp f p μ) : MemLp (fun t => f (a * t * b)) p μ := by
  have hr : MemLp f p (Measure.map (· * b) μ) := by
    rw [map_right_mul_eq_modularCharacterFun_smul]
    exact hf.smul_measure_nnreal
  have hl : MemLp (fun t => f (t * b)) p (Measure.map (a * ·) μ) := by
    rw [map_mul_left_eq_self]
    exact hr.comp_of_map (measurable_mul_const b).aemeasurable
  exact hl.comp_of_map (measurable_const_mul a).aemeasurable

end DG
end

section

namespace DG
open ResearchSupport.Defs.Ramanujan

theorem coeff {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* Module.End ℂ V) (hs : ∀ x, SmoothVector π x)
    (hc : HasUnitaryCenter π) (x y : V) : ∃ c, Descends π x y c ∧ Continuous c := by
  obtain ⟨χ,hχ,hz⟩ := hc
  let f := fun g : G => ‖inner ℂ (π g x) y‖
  have hconst (g k : G) (h : QuotientGroup.leftRel (Subgroup.center G) g k) : f g = f k := by
    let z : Subgroup.center G := ⟨g⁻¹ * k, QuotientGroup.leftRel_apply.mp h⟩
    have he : k = g * z.val := (mul_inv_cancel_left g k).symm
    unfold f
    rw [he, map_mul, mul_apply_eq_comp, hz, map_smul, inner_smul_left, norm_mul,
      RCLike.norm_conj, hχ, one_mul]
  refine ⟨Quotient.lift f hconst,fun _ => rfl,continuous_quot_lift hconst ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro g
  have hopen : IsOpen {k : G | π k x = x} := hs x
  have hne : ∀ᶠ k in nhds g, π (g⁻¹ * k) x = x :=
    (hopen.preimage (continuous_const.mul continuous_id)).mem_nhds
      (by change π (g⁻¹ * g) x = x; simp)
  apply (continuousAt_const (y:=f g)).congr_of_eventuallyEq
  filter_upwards [hne] with k hk
  have he : π g x = π k x := by
    calc π g x = π g (π (g⁻¹ * k) x) := by rw [hk]
         _ = π k x := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  unfold f
  rw [he]

end DG
end

section
open ResearchSupport.Defs.Ramanujan MeasureTheory Filter
set_option maxHeartbeats 700000 in
theorem Conjectures.GeneralizedRamanujan.DiagonalCoefficientTest : (by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace (G ⧸ Subgroup.center G)] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : G →* Module.End ℂ V),
    ResearchSupport.Defs.Ramanujan.SmoothIrreducible π → (∀ x, ResearchSupport.Defs.Ramanujan.SmoothVector π x) →
    ResearchSupport.Defs.Ramanujan.IsUnitaryAction π → ResearchSupport.Defs.Ramanujan.HasUnitaryCenter π →
    letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
    ∀ (μ : MeasureTheory.Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure] [μ.InnerRegular]
      (x : V), x ≠ 0 → (ResearchSupport.Defs.Ramanujan.CoefficientBound π μ ↔
        (∃ c, ResearchSupport.Defs.Ramanujan.Descends π x x c ∧ ∀ ε : ℝ, 0 < ε → MeasureTheory.MemLp c (ENNReal.ofReal (2+ε)) μ))) := by
  classical
  intro G _ _ _ _ V _ _ π hir hs hu hc μ _ _ x hx
  let H := G ⧸ Subgroup.center G
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  constructor
  · intro h
    exact h x x (hs _) (hs _)
  rintro ⟨c,hc',hmem⟩ u v _ _
  choose C hd hcont using DG.coeff π hs hc
  refine ⟨C u v, hd u v, fun ε hε => ?_⟩
  let s := Set.range (fun g : G => π g x)
  have hall (z : V) : z ∈ Submodule.span ℂ s := by
    have hst : ∀ a y, y ∈ Submodule.span ℂ s → π a y ∈ Submodule.span ℂ s := by
      intro a y hy
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨g,rfl⟩ := hb
        exact Submodule.subset_span ⟨a*g,by simp⟩
      | zero => simp
      | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
      | smul _ _ _ i => rw [map_smul]; exact Submodule.smul_mem _ _ i
    rcases hir.2 _ hst with h|h
    · have hxx : x ∈ Submodule.span ℂ s := Submodule.subset_span ⟨1,by simp⟩
      rw [h, Submodule.mem_bot] at hxx
      exact (hx hxx).elim
    rw [h]
    trivial
  let p := ENNReal.ofReal (2+ε)
  refine Submodule.span_induction₂ (p := fun y z _ _ => MemLp (C y z) p μ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hall u) (hall v)
  · rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    have he : C (π g x) (π h x) = (fun t : H => c ((QuotientGroup.mk h⁻¹ : H)*t*(QuotientGroup.mk g : H))) := by
      funext t
      obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective t
      rw [hd _ _,← QuotientGroup.mk_mul,← QuotientGroup.mk_mul,hc',← hu h⁻¹ (π k (π g x)) (π h x)]
      have eh : π h⁻¹ (π h x) = x := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one];rfl
      rw [eh]
      simp only [map_mul, mul_apply_eq_comp]
    rw [he]
    exact DG.shift μ _ _ (hmem ε hε)
  · intro y _
    have e : C 0 y = 0 := by
      funext t
      obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective t
      simp [hd _ _ k]
    rw [e]
    exact MemLp.zero
  · intro y _
    have e : C y 0 = 0 := by
      funext t
      obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective t
      simp [hd _ _ k]
    rw [e]
    exact MemLp.zero
  · intro a b z _ _ _ i j
    refine (i.add j).mono' (hcont _ _).aestronglyMeasurable (Eventually.of_forall ?_)
    intro t
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective t
    simp only [Pi.add_apply, hd _ _ k, map_add, inner_add_left, Real.norm_eq_abs,abs_norm]
    exact norm_add_le _ _
  · intro a b z _ _ _ i j
    refine (i.add j).mono' (hcont _ _).aestronglyMeasurable (Eventually.of_forall ?_)
    intro t
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective t
    simp only [Pi.add_apply, hd _ _ k, inner_add_right, Real.norm_eq_abs,abs_norm]
    exact norm_add_le _ _
  · intro a y z _ _ i
    refine (i.const_mul ‖a‖).mono' (hcont _ _).aestronglyMeasurable (Eventually.of_forall ?_)
    intro t
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective t
    simp [hd _ _ k, norm_mul,mul_comm]
  · intro a y z _ _ i
    refine (i.const_mul ‖a‖).mono' (hcont _ _).aestronglyMeasurable (Eventually.of_forall ?_)
    intro t
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective t
    simp [hd _ _ k, norm_mul]
end
