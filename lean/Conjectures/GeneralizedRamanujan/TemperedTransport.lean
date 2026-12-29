import Mathlib
import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor

namespace TT
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.GroupModel

variable {A H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [IsTopologicalGroup A] [IsTopologicalGroup H] in
theorem bij (π : A →* Module.End ℂ V) (σ : H →* Module.End ℂ W)
    (e : A ≃ₜ* H) (hπ : SmoothAdmissibleUnitary π) (hσ : SmoothAdmissibleUnitary σ)
    (T : V →ₗ[ℂ] W) (ht : T ≠ 0)
    (eq : ∀ g x, T (π g x) = σ (e g) (T x)) : Function.Bijective T := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply (hπ.1.2 (LinearMap.ker T) ?_).resolve_right
    · exact fun h => ht (LinearMap.ker_eq_top.mp h)
    · intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [eq, hx, map_zero]
  · apply LinearMap.range_eq_top.mp
    apply (hσ.1.2 (LinearMap.range T) ?_).resolve_left
    · exact fun h => ht (LinearMap.range_eq_bot.mp h)
    · rintro g _ ⟨x,rfl⟩
      exact ⟨π (e.symm g) x, by rw [eq,e.apply_symm_apply]⟩

omit [IsTopologicalGroup H] in
theorem coeff (π : A →* Module.End ℂ V) (σ : H →* Module.End ℂ W)
    (e : A ≃ₜ* H) (K : Subgroup A) (hc : IsCompact (K : Set A)) (ho : IsOpen (K : Set A))
    (_hπ : SmoothAdmissibleUnitary π) (hσ : SmoothAdmissibleUnitary σ)
    (T : V →ₗ[ℂ] W) (ht : Function.Surjective T)
    (eq : ∀ g x, T (π g x) = σ (e g) (T x))
    (repr : ∀ (U : Subgroup A), IsCompact (U : Set A) → IsOpen (U : Set A) →
      ∀ f : V →ₗ[ℂ] ℂ, (∀ g ∈ U, ∀ x, f (π g x) = f x) →
      ∃ z : V, ∀ x, f x = inner ℂ z x) :
    ∀ x y : W, ∃ a b : V, ∀ g : A, inner ℂ (σ (e g) x) y = inner ℂ (π g a) b := by
  intro x y
  obtain ⟨a,rfl⟩ := ht x
  let S := (LocalExtraction.stab σ y).comap e.toMonoidHom
  have hS : IsOpen (S : Set A) := (hσ.2.1 y).preimage e.continuous
  let f := (innerSL ℂ y).toLinearMap.comp T
  have hi : ∀ g ∈ K ⊓ S, ∀ v, f (π g v) = f v := by
    intro g hg v
    change inner ℂ y (T (π g v)) = inner ℂ y (T v)
    rw [eq]
    have hy : σ (e g) y = y := hg.2
    simpa only [hy] using hσ.2.2.1 (e g) y (T v)
  obtain ⟨b,hb⟩ := repr (K ⊓ S) (hc.inter_right (S.isClosed_of_isOpen hS)) (ho.inter hS) f hi
  refine ⟨a,b,fun g => ?_⟩
  have h : inner ℂ y (T (π g a)) = inner ℂ b (π g a) := hb _
  rw [eq] at h
  rw [← inner_conj_symm, h, inner_conj_symm]

end TT

/- SPDX-License-Identifier: Apache-2.0
   The orbit sum adapts LocalExtraction.fixed_nonzero from CuspidalLocalFactor. -/
namespace TT
open ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.GroupModel
open ResearchSupport.Defs.Ramanujan.C3.LocalExtraction

theorem rep {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : A →* Module.End ℂ V) (hπ : SmoothAdmissibleUnitary π)
    (K : Subgroup A) (hc : IsCompact (K : Set A)) (ho : IsOpen (K : Set A))
    (f : V →ₗ[ℂ] ℂ) (h : ∀ g ∈ K, ∀ x, f (π g x) = f x) :
    ∃ z : V, ∀ x, f x = inner ℂ z x := by
  classical
  let _ : FiniteDimensional ℂ (fixedSpace π K) := hπ.2.2.2.2 K ho hc
  let _ := FiniteDimensional.completeSpace ℂ (fixedSpace π K)
  let l := f.comp (fixedSpace π K).subtype
  obtain ⟨z,hz⟩ := (InnerProductSpace.toDual ℂ (fixedSpace π K)).surjective l.toContinuousLinearMap
  refine ⟨z.val,fun x => ?_⟩
  let D := (finite_orbit π hπ.2.1 K hc x).toFinset
  have hd (y : V) : y ∈ D ↔ ∃ g : K, π g.val x = y := Set.Finite.mem_toFinset _
  have stable' (a : A) (ha : a ∈ K) (y : V) (hy : y ∈ D) : π a y ∈ D := by
    obtain ⟨b,rfl⟩ := (hd y).mp hy
    exact (hd _).mpr ⟨⟨a * b.val, K.mul_mem ha b.property⟩, act π _ _ _⟩
  have fixed : (∑ y ∈ D, y) ∈ fixedSpace π K := by
    intro a ha
    rw [map_sum]
    refine Finset.sum_bij' (fun y _ => π a y) (fun y _ => π a⁻¹ y)
      (stable' a ha) (stable' a⁻¹ (K.inv_mem ha)) ?_ ?_ (by intros; rfl)
    · intro y _
      rw [← act,inv_mul_cancel]; simp
    · intro y _
      rw [← act,mul_inv_cancel]; simp
  have eq : f (∑ y ∈ D, y) = inner ℂ z.val (∑ y ∈ D, y) :=
    (DFunLike.congr_fun hz (⟨_,fixed⟩ : fixedSpace π K)).symm
  have pos : 0 < D.card := Finset.card_pos.mpr ⟨π (1 : K).val x,(hd _).mpr ⟨1,rfl⟩⟩
  apply mul_left_cancel₀ (show (D.card : ℂ) ≠ 0 by exact_mod_cast pos.ne')
  rw [map_sum,inner_sum] at eq
  calc
    _ = ∑ y ∈ D, f x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ y ∈ D, f y := by
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨a,rfl⟩ := (hd _).mp hy
      exact (h a.val a.property x).symm
    _ = ∑ y ∈ D, inner ℂ z.val y := eq
    _ = ∑ y ∈ D, inner ℂ z.val x := by
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨a,rfl⟩ := (hd _).mp hy
      have he := hπ.2.2.1 a.val z.val x
      rw [z.property a.val a.property] at he
      exact he
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end TT

namespace TT
open MeasureTheory ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.C3.GroupModel

variable {A H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

noncomputable def centerQuot (e : A ≃ₜ* H) :
    (A ⧸ Subgroup.center A) ≃ₜ* (H ⧸ Subgroup.center H) where
  toMulEquiv := QuotientGroup.congr _ _ e.toMulEquiv (Subgroup.map_center_eq e.toMulEquiv)
  continuous_toFun := by
    apply (QuotientGroup.isQuotientMap_mk (Subgroup.center A)).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp e.continuous
  continuous_invFun := by
    apply (QuotientGroup.isQuotientMap_mk (Subgroup.center H)).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp e.symm.continuous

theorem transport (π : A →* Module.End ℂ V) (σ : H →* Module.End ℂ W)
    (e : A ≃ₜ* H) (hσ : SmoothAdmissibleUnitary σ)
    (h : ∀ x y : W, ∃ a b : V, ∀ g : A, inner ℂ (σ (e g) x) y = inner ℂ (π g a) b) :
    TemperedUnitary π → TemperedUnitary σ := by
  let : MeasurableSpace (A ⧸ Subgroup.center A) := borel _
  let : MeasurableSpace (H ⧸ Subgroup.center H) := borel _
  let : BorelSpace (A ⧸ Subgroup.center A) := ⟨rfl⟩
  let : BorelSpace (H ⧸ Subgroup.center H) := ⟨rfl⟩
  rintro ⟨hπ, μ, hμ, hc⟩
  let E := centerQuot e
  let _ : μ.IsHaarMeasure := hμ
  refine ⟨hσ, μ.map E, E.isHaarMeasure_map μ, ?_⟩
  intro x y _ _
  obtain ⟨a,b,hab⟩ := h x y
  obtain ⟨c,hc₁,hc₂⟩ := hc a b (hπ.2.1 a) (hπ.2.1 b)
  refine ⟨c ∘ E.symm, ?_, ?_⟩
  · intro g
    obtain ⟨u, rfl⟩ := e.surjective g
    change c (E.symm (E (QuotientGroup.mk u))) = _
    rw [E.symm_apply_apply, hc₁, hab]
  · intro ε hε
    apply E.toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff.mpr
    change MemLp ((c ∘ E.symm) ∘ E) _ μ
    have eq : (c ∘ E.symm) ∘ E = c := by
      funext t
      exact congrArg c (E.symm_apply_apply t)
    rw [eq]
    exact hc₂ ε hε

end TT

theorem Conjectures.GeneralizedRamanujan.TemperedTransport : (by
  classical
  exact ∀ (A H : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (π : A →* Module.End ℂ V) (σ : H →* Module.End ℂ W)
    (e : A ≃ₜ* H) (K : Subgroup A), IsCompact (K : Set A) → IsOpen (K : Set A) →
    ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π → ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary σ →
    ∀ T : V →ₗ[ℂ] W, T ≠ 0 → (∀ g x, T (π g x) = σ (e g) (T x)) →
      (ResearchSupport.Defs.Ramanujan.C3.TemperedUnitary π ↔ ResearchSupport.Defs.Ramanujan.C3.TemperedUnitary σ)) := by
  intro A H _ _ _ _ _ _ V W _ _ _ _ π σ e K hc ho hπ hσ T ht eq
  have hbi := TT.bij π σ e hπ hσ T ht eq
  let u := LinearEquiv.ofBijective T hbi
  have hinv : ∀ g x, u.symm (σ g x) = π (e.symm g) (u.symm x) := by
    intro g x
    apply u.injective
    rw [u.apply_symm_apply]
    change _ = T (π _ _)
    rw [eq, e.apply_symm_apply]
    exact congrArg (σ g) (u.apply_symm_apply x).symm
  constructor
  · exact TT.transport π σ e hσ
      (TT.coeff π σ e K hc ho hπ hσ T hbi.2 eq (TT.rep π hπ))
  · let L := K.map e.toMonoidHom
    have hL : IsCompact (L : Set H) := hc.image e.continuous
    have hoL : IsOpen (L : Set H) := e.toHomeomorph.isOpenMap _ ho
    exact TT.transport σ π e.symm hπ
      (TT.coeff σ π e.symm L hL hoL hσ hπ u.symm.toLinearMap u.symm.surjective hinv (TT.rep σ hσ))
