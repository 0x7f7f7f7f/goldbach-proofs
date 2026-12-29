import Mathlib
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
namespace SFR

open Module

section Semisimple
variable {R V W : Type} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

private theorem ssProd [IsSemisimpleModule R V] [IsSemisimpleModule R W] :
    IsSemisimpleModule R (V × W) := by
  let f := LinearMap.inl R V W
  let g := LinearMap.inr R V W
  have h : f.range ⊔ g.range = ⊤ := by
    refine top_unique ?_
    rintro ⟨v,w⟩ _
    exact Submodule.mem_sup.mpr
      ⟨f v, ⟨v, rfl⟩, g w, ⟨w, rfl⟩, by simp [f, g]⟩
  have h' := IsSemisimpleModule.sup (IsSemisimpleModule.range f) (IsSemisimpleModule.range g)
  rw [h] at h'
  exact IsSemisimpleModule.congr Submodule.topEquiv.symm

private theorem commonPart [IsSemisimpleModule R V] {f : V →ₗ[R] W} (hf : f ≠ 0) :
    ∃ (A : Submodule R V) (B : Submodule R W),
      Nontrivial A ∧ Nontrivial B ∧ Nonempty (A ≃ₗ[R] B) := by
  obtain ⟨A, hA⟩ := exists_isCompl f.ker
  let e := (f.ker.quotientEquivOfIsCompl A hA).symm.trans f.quotKerEquivRange
  have : Nontrivial f.range := f.range.nontrivial_iff_ne_bot.mpr
    (mt LinearMap.range_eq_bot.mp hf)
  exact ⟨A, f.range, e.symm.injective.nontrivial, inferInstance, ⟨e⟩⟩

/-- In the absence of cross maps the first projection commutes with the commutant.
The finite-module Jacobson density theorem then represents it by one scalar of R. -/
private theorem separate (k : Type) [Field k] [Algebra k R]
    [Module k V] [Module k W] [IsScalarTower k R V] [IsScalarTower k R W]
    [FiniteDimensional k V] [FiniteDimensional k W]
    [IsSemisimpleModule R V] [IsSemisimpleModule R W]
    (h₁ : ∀ f : V →ₗ[R] W, f = 0) (h₂ : ∀ f : W →ₗ[R] V, f = 0) :
    ∃ r : R, (∀ v : V, r • v = v) ∧ (∀ w : W, r • w = 0) := by
  let p : End (End R (V × W)) (V × W) :=
    { toFun := fun x => (x.1, 0)
      map_add' := by intros; simp
      map_smul' := by
        rintro a ⟨v,w⟩
        have h₃ : (a (v, 0)).2 = 0 :=
          DFunLike.congr_fun
            (h₁ ((LinearMap.snd R V W).comp (a.comp (LinearMap.inl R V W)))) v
        have h₄ : (a (0, w)).1 = 0 :=
          DFunLike.congr_fun
            (h₂ ((LinearMap.fst R V W).comp (a.comp (LinearMap.inr R V W)))) w
        change ((a (v,w)).1, (0 : W)) = a (v,0)
        apply Prod.ext
        · have eq : a (v,w) = a (v,0) + a (0,w) := by rw [← map_add]; simp
          rw [eq]
          simp [h₄]
        · exact h₃.symm }
  have : IsSemisimpleModule R (V × W) := ssProd
  have : Module.Finite (End R (V × W)) (V × W) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective p
  exact ⟨r, fun v => congrArg Prod.fst (DFunLike.congr_fun hr (v,0)),
    fun w => congrArg Prod.snd (DFunLike.congr_fun hr (0,w))⟩

variable (k : Type) [Field k] [Algebra k R] [Module k V] [Module k W]
  [IsScalarTower k R V] [IsScalarTower k R W]

private def tr (V : Type) [AddCommGroup V] [Module k V] [Module R V]
    [IsScalarTower k R V] (r : R) : k :=
  LinearMap.trace k V (Algebra.lsmul k k V r)

private theorem tr_equiv (e : V ≃ₗ[R] W) (r : R) : tr k V r = tr k W r := by
  have he : (e.restrictScalars k).conj (Algebra.lsmul k k V r) = Algebra.lsmul k k W r := by
    apply LinearMap.ext
    intro w
    change e (r • e.symm w) = r • w
    rw [map_smul, e.apply_symm_apply]
  unfold tr
  rw [← he, LinearMap.trace_conj']

private theorem tr_prod [FiniteDimensional k V] [FiniteDimensional k W] (r : R) :
    tr k (V × W) r = tr k V r + tr k W r :=
  LinearMap.trace_prodMap' (Algebra.lsmul k k V r) (Algebra.lsmul k k W r)

variable [CharZero k]

private theorem zero_of_separated [FiniteDimensional k V] [FiniteDimensional k W]
    (he : ∀ r : R, tr k V r = tr k W r)
    (r : R) (hv : ∀ v : V, r • v = v) (hw : ∀ w : W, r • w = 0) :
    Subsingleton V := by
  have hx : Algebra.lsmul k k V r = 1 := LinearMap.ext hv
  have hy : Algebra.lsmul k k W r = 0 := LinearMap.ext hw
  have h := he r
  rw [tr, tr, hx, hy, LinearMap.trace_one, map_zero, Nat.cast_eq_zero] at h
  exact (Module.finrank_eq_zero_iff_of_free k V).mp h

private theorem iso_of_tr (d : ℕ) :
    ∀ (V W : Type) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
      [Module k V] [Module k W] [IsScalarTower k R V] [IsScalarTower k R W]
      [FiniteDimensional k V] [FiniteDimensional k W]
      [IsSemisimpleModule R V] [IsSemisimpleModule R W],
      finrank k V = d → (∀ r : R, tr k V r = tr k W r) → Nonempty (V ≃ₗ[R] W) := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V W _ _ _ _ _ _ _ _ _ _ _ _ hd he
    by_cases h : ∃ (A : Submodule R V) (B : Submodule R W),
        Nontrivial A ∧ Nontrivial B ∧ Nonempty (A ≃ₗ[R] B)
    · obtain ⟨A, B, hA, _, ⟨e⟩⟩ := h
      obtain ⟨C, hC⟩ := exists_isCompl A
      obtain ⟨D, hD⟩ := exists_isCompl B
      have : FiniteDimensional k A :=
        Module.Finite.of_injective (A.subtype.restrictScalars k) A.subtype_injective
      have : FiniteDimensional k B :=
        Module.Finite.of_injective (B.subtype.restrictScalars k) B.subtype_injective
      have : FiniteDimensional k C :=
        Module.Finite.of_injective (C.subtype.restrictScalars k) C.subtype_injective
      have : FiniteDimensional k D :=
        Module.Finite.of_injective (D.subtype.restrictScalars k) D.subtype_injective
      let f := A.prodEquivOfIsCompl C hC
      let g := B.prodEquivOfIsCompl D hD
      have lt : finrank k C < d := by
        have eq := (f.restrictScalars k).finrank_eq
        rw [finrank_prod, hd] at eq
        have hp : 0 < finrank k A := Module.finrank_pos
        omega
      have he' (r : R) : tr k C r = tr k D r := by
        have eq := he r
        rw [← tr_equiv k f, ← tr_equiv k g, tr_prod, tr_prod, tr_equiv k e] at eq
        exact add_left_cancel eq
      obtain ⟨i⟩ := ih _ lt C D rfl he'
      exact ⟨f.symm.trans ((e.prodCongr i).trans g)⟩
    · have h₁ (f : V →ₗ[R] W) : f = 0 := by
        by_contra hf
        exact h (commonPart hf)
      have h₂ (f : W →ₗ[R] V) : f = 0 := by
        by_contra hf
        obtain ⟨B, A, hb, ha, ⟨e⟩⟩ := commonPart hf
        exact h ⟨A, B, ha, hb, ⟨e.symm⟩⟩
      obtain ⟨r, hr, hr'⟩ := separate k h₁ h₂
      obtain ⟨s, hs, hs'⟩ := separate k h₂ h₁
      have hV := zero_of_separated k he r hr hr'
      have hW := zero_of_separated k (fun a => (he a).symm) s hs hs'
      exact ⟨LinearEquiv.ofSubsingleton V W⟩

end Semisimple

section Matrices
open UPEC
open scoped MonoidAlgebra

variable {k H : Type} [Field k] [Group H] {n : ℕ}

private def reprOf (r : H →* Mat k n) : Representation k H (Vec k n) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp r

private theorem ss_of_stable (r : H →* Mat k n) (hr : SS r) :
    IsSemisimpleModule k[H] (reprOf r).asModule := by
  rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  constructor
  intro A
  obtain ⟨B, hb, h⟩ := hr A.toSubmodule (fun g v hv => A.apply_mem_toSubmodule g hv)
  refine ⟨⟨B, fun g v hv => hb g v hv⟩, IsCompl.of_eq ?_ ?_⟩
  · exact Subrepresentation.toSubmodule_injective h.inf_eq_bot
  · exact Subrepresentation.toSubmodule_injective h.sup_eq_top

private theorem tr_asModule (r : H →* Mat k n) (x : k[H]) :
    tr k (reprOf r).asModule x =
      LinearMap.trace k _ ((reprOf r).asAlgebraHom x) := by
  let ρ := reprOf r
  have hx : ρ.asModuleEquiv.conj (Algebra.lsmul k k ρ.asModule x) = ρ.asAlgebraHom x := by
    apply LinearMap.ext
    intro v
    change ρ.asModuleEquiv (x • ρ.asModuleEquiv.symm v) = ρ.asAlgebraHom x v
    rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
  change LinearMap.trace k _ (Algebra.lsmul k k ρ.asModule x) =
    LinearMap.trace k _ (ρ.asAlgebraHom x)
  rw [← hx, LinearMap.trace_conj']

private theorem algebra_tr (r q : H →* Mat k n)
    (he : ∀ h, Matrix.trace (r h) = Matrix.trace (q h)) (x : k[H]) :
    tr k (reprOf r).asModule x = tr k (reprOf q).asModule x := by
  rw [tr_asModule, tr_asModule]
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    change LinearMap.trace k _ (r g).toLin' = LinearMap.trace k _ (q g).toLin'
    simpa only [Matrix.trace_toLin'_eq] using he g
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | smul c a ha => rw [map_smul, map_smul, map_smul, map_smul, ha]

theorem traceIso [CharZero k] [IsAlgClosed k]
    (r q : H →* Mat k n) (hr : SS r) (hq : SS q)
    (he : ∀ h, Matrix.trace (r h) = Matrix.trace (q h)) :
    ∃ x : Mat k n, IsUnit x ∧ ∀ h, x * r h = q h * x := by
  have hs₁ := ss_of_stable r hr
  have hs₂ := ss_of_stable q hq
  obtain ⟨e⟩ := iso_of_tr (R := k[H]) k _ (reprOf r).asModule (reprOf q).asModule
    rfl (algebra_tr r q he)
  let f := (reprOf r).asModuleEquiv.symm.trans
    ((e.restrictScalars k).trans (reprOf q).asModuleEquiv)
  refine ⟨LinearMap.toMatrix' f.toLinearMap, LinearMap.isUnit_toMatrix'_iff.mpr
    ((Module.End.isUnit_iff _).mpr f.bijective), ?_⟩
  intro g
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul, map_mul]
  change (LinearMap.toMatrix' f.toLinearMap).toLin' * (r g).toLin' =
    (q g).toLin' * (LinearMap.toMatrix' f.toLinearMap).toLin'
  rw [Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  change (reprOf q).asModuleEquiv (e ((reprOf r).asModuleEquiv.symm (reprOf r g v))) =
    reprOf q g ((reprOf q).asModuleEquiv (e ((reprOf r).asModuleEquiv.symm v)))
  rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
    Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]

end Matrices
end SFR
