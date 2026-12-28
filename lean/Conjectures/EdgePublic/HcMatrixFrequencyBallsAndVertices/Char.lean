import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace MFreq


theorem char : ∀ (F : Type*) [NontriviallyNormedField F]
 (ψ : F → ℂ) (χ : F → LocallyConstant F ℂ),
 ψ 0=1 → (∀ x y, ψ (x+y)=ψ x*ψ y) →
 (∀ x z, χ x z=ψ (z*x)) →
 ∀ (K C : Set F), IsCompact K → IsCompact C →
 ∃ (L : AddSubgroup F) (V : Submodule ℂ (C → ℂ)),
 IsOpen (L : Set F) ∧ Module.Finite ℂ V ∧
 ∀ W : LocallyConstant F ℂ →ₗ[ℂ] ℂ,
 (∀ f, (∀ z∈K, f z=0) → W f=0) →
 IsLocallyConstant (fun x => W (χ x)) ∧
 (∀ x l, l∈L → W (χ (x+l))=W (χ x)) ∧
 (fun x : C => W (χ x.val))∈V ∧
 ∃ B : ℝ, ∀ x∈C, ‖W (χ x)‖≤B := by
  intro F _ ψ χ h0 hadd hχ K C hK hC
  have hp : IsLocallyConstant ψ := by
    have he : ψ = ⇑(χ 1) := by funext z; simp [hχ]
    rw [he]
    exact (χ 1).isLocallyConstant
  let L : AddSubgroup F :=
    ⟨⟨⟨{l | ∀ z ∈ K, ψ (z*l) = 1}, by
        intro a b ha hb z hz
        rw [mul_add, hadd, ha z hz, hb z hz, one_mul]⟩, by simp [h0]⟩, by
        intro a ha z hz
        have h := hadd (z*a) (z * -a)
        simpa [ha z hz, h0] using h.symm⟩
  have hopen : IsOpen (L : Set F) := by
    have ho : IsOpen {p : F × F | ψ (p.1*p.2) = 1} :=
      (hp.isOpen_fiber 1).preimage (continuous_fst.mul continuous_snd)
    obtain ⟨u, v, _, hv, huK, hv0, huv⟩ :=
      generalized_tube_lemma hK (isCompact_singleton (x := (0:F))) ho (by
        rintro ⟨z,l⟩ ⟨_,hl⟩
        change l = 0 at hl
        simp [hl, h0])
    exact L.isOpen_of_mem_nhds (Filter.mem_of_superset (hv.mem_nhds (hv0 rfl))
      (fun l hl z hz => huv (show (z,l) ∈ u ×ˢ v from ⟨huK hz, hl⟩)))
  let R : F → K → ℂ := fun x z => χ x z.val
  have hshift (x l : F) (hl : l ∈ L) : R (x+l) = R x := by
    funext z
    dsimp only [R]
    rw [hχ, hχ, mul_add, hadd, hl z.val z.property, mul_one]
  have hloc : IsLocallyConstant R := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨{y | y-x ∈ L}, hopen.preimage (continuous_id.sub continuous_const),
      by simp, fun y hy => ?_⟩
    simpa using hshift x (y-x) hy
  let r : C → K → ℂ := fun x => R x.val
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hr : IsLocallyConstant r := hloc.comp_continuous continuous_subtype_val
  let : Fintype (Set.range r) := hr.range_finite.fintype
  let P : (Set.range r → ℂ) →ₗ[ℂ] (C → ℂ) :=
    { toFun := fun f x => f (Set.rangeFactorization r x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨L, P.range, hopen, Module.Finite.range P, ?_⟩
  intro W hW
  have heq (x y : F) (he : R x = R y) : W (χ x) = W (χ y) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hW
    intro z hz
    exact sub_eq_zero.mpr (congrFun he ⟨z,hz⟩)
  have hw : IsLocallyConstant (fun x => W (χ x)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact (hloc.eventually_eq x).mono fun y hy => heq y x hy
  refine ⟨hw, fun x l hl => heq _ _ (hshift x l hl), ?_,
    hC.exists_bound_of_continuousOn hw.continuous.continuousOn⟩
  refine ⟨fun t => W (χ t.property.choose.val), ?_⟩
  funext x
  exact heq _ _ (Set.rangeFactorization r x).property.choose_spec

end MFreq
