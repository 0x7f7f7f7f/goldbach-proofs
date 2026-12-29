import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Ps
open LinearMap
variable {R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

theorem pi_zero {I J : Type} [Fintype I] (h : ∀ f : M →ₗ[R] N, f = 0)
    (F : (I → M) →ₗ[R] (J → N)) (x : I → M) : F x = 0 := by
  classical
  rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  ext j
  exact LinearMap.congr_fun (h ((proj j).comp (F.comp (single R (fun _ => M) i)))) (x i)

variable [IsSemisimpleModule R M] [IsSemisimpleModule R N]

theorem separate {I J : Type} [Fintype I] [Fintype J] (x : I → M) (y : J → N)
    (h : ∀ f : M →ₗ[R] N, f = 0) (h' : ∀ f : N →ₗ[R] M, f = 0) :
    ∃ r : R, r • x = x ∧ r • y = 0 := by
  let X := I → M
  let Y := J → N
  have : IsSemisimpleModule R (X × Y) := by
    rw [← Submodule.topEquiv.isSemisimpleModule_iff_of_bijective
      (LinearEquiv.bijective _), ← LinearMap.sup_range_inl_inr]
    exact .sup (.range _) (.range _)
  let U := Submodule.span R ({(x,y)} : Set (X × Y))
  obtain ⟨T,ht⟩ := exists_isCompl U
  let p := U.projection T ht
  have hp : p (x,y) = (x,y) :=
    Submodule.projection_apply_of_mem_left ht (Submodule.subset_span (Set.mem_singleton _))
  have h₁ : (p (x,0)).2 = 0 :=
    pi_zero h ((snd R X Y).comp (p.comp (inl R X Y))) x
  have h₂ : (p (0,y)).1 = 0 :=
    pi_zero h' ((fst R X Y).comp (p.comp (inr R X Y))) y
  have h₃ : p (x,0) = (x,0) := by
    have he : p (x,0) + p (0,y) = (x,y) := by rw [← map_add]; simpa using hp
    exact Prod.ext (by simpa [h₂] using congrArg Prod.fst he) h₁
  have hu : (x,(0:Y)) ∈ U := h₃ ▸ Submodule.projection_apply_mem ht (x,0)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨r,congrArg Prod.fst hr,congrArg Prod.snd hr⟩

omit [IsSemisimpleModule R N] in
theorem pair (f : M →ₗ[R] N) (hf : f ≠ 0) :
    ∃ (P : Submodule R M) (Q : Submodule R N), P ≠ ⊥ ∧ Q ≠ ⊥ ∧ Nonempty (P ≃ₗ[R] Q) := by
  obtain ⟨P,hp⟩ := exists_isCompl (ker f)
  let e := ((ker f).quotientEquivOfIsCompl P hp).symm.trans f.quotKerEquivRange
  have hq : range f ≠ ⊥ := fun h => hf (range_eq_bot.mp h)
  have := (range f).nontrivial_iff_ne_bot.mpr hq
  exact ⟨P,range f,P.nontrivial_iff_ne_bot.mp e.symm.injective.nontrivial,hq,⟨e⟩⟩
end Ps

namespace Ps
open LinearMap Module
noncomputable section
variable (k : Type) {R : Type} (M N : Type) [Field k] [Ring R] [Algebra k R]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [Module R M] [Module R N] [IsScalarTower k R M] [IsScalarTower k R N]

def ch (r : R) := trace k M (Algebra.lsmul k k M r)

variable {M N}
theorem equiv (e : M ≃ₗ[R] N) (r : R) : ch k M r = ch k N r := by
  unfold ch
  rw [← trace_conj' _ (e.restrictScalars k)]
  congr 1
  ext x
  change e (r • e.symm x) = r • x
  rw [map_smul,e.apply_symm_apply]

variable [Module.Finite k M] [Module.Finite k N]
theorem pfinite (P : Submodule R M) : Module.Finite k P :=
  Module.Finite.of_injective (P.subtype.restrictScalars k) P.subtype_injective

theorem split (P Q : Submodule R M) (h : IsCompl P Q) (r : R) :
    ch k M r = ch k P r + ch k Q r := by
  rw [← equiv k (P.prodEquivOfIsCompl Q h) r]
  have := pfinite k P
  have := pfinite k Q
  exact trace_prodMap' (Algebra.lsmul k k P r) (Algebra.lsmul k k Q r)

variable [CharZero k] [IsSemisimpleModule R M] [IsSemisimpleModule R N]
theorem shared [Nontrivial M] (ht : ∀ r : R, ch k M r = ch k N r) :
    ∃ (P : Submodule R M) (Q : Submodule R N), P ≠ ⊥ ∧ Q ≠ ⊥ ∧ Nonempty (P ≃ₗ[R] Q) := by
  by_cases h : ∃ f : M →ₗ[R] N, f ≠ 0
  · obtain ⟨f,hf⟩ := h
    exact pair f hf
  by_cases h' : ∃ f : N →ₗ[R] M, f ≠ 0
  · obtain ⟨f,hf⟩ := h'
    obtain ⟨Q,P,hq,hp,⟨e⟩⟩ := pair f hf
    exact ⟨P,Q,hp,hq,⟨e.symm⟩⟩
  push Not at h h'
  obtain ⟨r,hr,hs⟩ := separate (finBasis k M) (finBasis k N) h h'
  have h₁ : Algebra.lsmul k k M r = 1 := (finBasis k M).ext fun i => congrFun hr i
  have h₂ : Algebra.lsmul k k N r = 0 := (finBasis k N).ext fun i => congrFun hs i
  have e := ht r
  rw [ch,ch,h₁,h₂,map_zero,trace_one] at e
  exact False.elim ((Nat.cast_ne_zero.mpr (finrank_pos (R := k) (M := M)).ne') e)

theorem brauer (ht : ∀ r : R, ch k M r = ch k N r) : Nonempty (M ≃ₗ[R] N) := by
  induction hdm : finrank k M using Nat.strong_induction_on generalizing M N with
  | ind d ih =>
    cases subsingleton_or_nontrivial M with
    | inl hm =>
      cases subsingleton_or_nontrivial N with
      | inl hn => exact ⟨LinearEquiv.ofSubsingleton _ _⟩
      | inr hn =>
        obtain ⟨P,Q,_,hq,_⟩ := shared k (fun r => (ht r).symm)
        exact False.elim (hq (Subsingleton.elim _ _))
    | inr hm =>
      obtain ⟨P,Q,hp,_,⟨e⟩⟩ := shared k ht
      obtain ⟨U,hu⟩ := exists_isCompl P
      obtain ⟨W,hw⟩ := exists_isCompl Q
      have := pfinite k P
      have := pfinite k U
      have := pfinite k W
      have hr (r : R) : ch k U r = ch k W r := by
        have h := ht r
        rw [split k P U hu,split k Q W hw,equiv k e] at h
        exact add_left_cancel h
      have := P.nontrivial_iff_ne_bot.mpr hp
      have hd : finrank k U < d := by
        rw [← hdm,← ((P.prodEquivOfIsCompl U hu).restrictScalars k).finrank_eq,finrank_prod]
        exact Nat.lt_add_of_pos_left finrank_pos
      obtain ⟨f⟩ := ih _ hd hr rfl
      exact ⟨(P.prodEquivOfIsCompl U hu).symm.trans
        ((e.prodCongr f).trans (Q.prodEquivOfIsCompl W hw))⟩
end
end Ps


namespace Ps
open LinearMap
theorem repIso {k G V : Type} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ σ : Representation k G V)
    (hr : ρ.IsSemisimpleRepresentation) (hs : σ.IsSemisimpleRepresentation)
    (ht : ∀ g, trace k V (ρ g) = trace k V (σ g)) :
    ∃ e : V ≃ₗ[k] V, ∀ g x, e (ρ g x) = σ g (e x) := by
  have := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hr
  have := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp hs
  have htr (r : MonoidAlgebra k G) : ch k ρ.asModule r = ch k σ.asModule r := by
    change trace k V (ρ.asAlgebraHom r) = trace k V (σ.asAlgebraHom r)
    induction r using MonoidAlgebra.induction_on with
    | of g => rw [ρ.asAlgebraHom_of,σ.asAlgebraHom_of,ht]
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | smul a x hx => rw [map_smul,map_smul,map_smul,map_smul,hx]
  obtain ⟨e⟩ := brauer k htr
  refine ⟨ρ.asModuleEquiv.symm.trans ((e.restrictScalars k).trans σ.asModuleEquiv),?_⟩
  intro g x
  change σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g x))) =
    σ g (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm x)))
  rw [ρ.asModuleEquiv_symm_map_rho,map_smul,σ.asModuleEquiv_map_smul,σ.asAlgebraHom_of]
end Ps

theorem Conjectures.Liuxiv.PseudocharTraceUnique : (∀ (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G] (n : ℕ)
  (ρ σ : G →* Matrix.GeneralLinearGroup (Fin n) k),
  let rep := fun τ : G →* Matrix.GeneralLinearGroup (Fin n) k =>
    (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp τ)
  Representation.IsSemisimpleRepresentation (k := k) (rep ρ) →
  Representation.IsSemisimpleRepresentation (k := k) (rep σ) →
  (∀ g, Matrix.trace (ρ g).val = Matrix.trace (σ g).val) →
  ∃ P : Matrix.GeneralLinearGroup (Fin n) k, ∀ g, P * ρ g * P⁻¹ = σ g) := by
  intro k G _ _ _ _ n ρ σ rep hr hs ht
  obtain ⟨e,he⟩ := Ps.repIso (k := k) (rep ρ) (rep σ) hr hs (by
    intro g
    change LinearMap.trace k _ (Matrix.toLin' (ρ g).val) =
      LinearMap.trace k _ (Matrix.toLin' (σ g).val)
    rw [Matrix.trace_toLin'_eq,Matrix.trace_toLin'_eq,ht])
  let u := LinearMap.GeneralLinearGroup.ofLinearEquiv e
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm u,?_⟩
  intro g
  rw [mul_inv_eq_iff_eq_mul]
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [map_mul,map_mul,MulEquiv.apply_symm_apply]
  apply Units.ext
  exact LinearMap.ext (he g)
