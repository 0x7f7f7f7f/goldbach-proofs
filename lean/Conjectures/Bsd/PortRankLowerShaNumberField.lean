import Mathlib

noncomputable section
open Classical Finset
namespace ShaTransfer

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
/-
The copied Mathlib source carries the following attribution:
Copyright (c) 2026 Edison Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, David Kurniadi Angdinata
-/
/-
Modified for Goldbach: the low-degree lemmas and the conjugacy calculation follow
OpenAI/math, lean/OAI/NumberTheory/ShaCohomology.lean, commit
25d68c071b4859f800ddbe07a3d51f37830104d2. We generalise universes, use the
pinned Mathlib's definition, and construct the reverse cocycle, restriction
criterion, and transport through a change of field and of universe here.
-/
open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology

section Complex

universe w

variable (C : CochainComplex (TopModuleCat.{w} ℤ) ℕ)

lemma injective_i : Function.Injective (C.iCycles 1).hom := by
  let a := C.cyclesIsKernel 1 2 (by simp)
  let b := TopModuleCat.isLimitKer (C.d 1 2)
  let e := a.conePointUniqueUpToIso b
  have h : e.hom ≫ TopModuleCat.kerι (C.d 1 2) = C.iCycles 1 :=
    a.conePointUniqueUpToIso_hom_comp b WalkingParallelPair.zero
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  rw [← h] at hxy
  exact hxy

lemma pi_properties :
    Function.Surjective (C.homologyπ 1).hom ∧
    ∀ z, (C.homologyπ 1).hom z = 0 ↔ ∃ a, (C.toCycles 0 1).hom a = z := by
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  constructor
  · intro x
    obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom.hom x)
    exact ⟨z, he ((ConcreteCategory.congr_hom h z).trans hz)⟩
  · intro z
    rw [← he.eq_iff, map_zero]
    change (C.homologyπ 1 ≫ e.hom).hom z = 0 ↔ _
    rw [h, TopModuleCat.hom_cokerπ]
    exact Submodule.Quotient.mk_eq_zero _

end Complex

universe u
variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep ℤ G}

abbrev cochain (z : cocycles X 1) : C(G, C(G, X)) :=
  ((homogeneousCochains X).iCycles 1).hom z |>.val

def eval (z : cocycles X 1) : C(G, X) := cochain z 1

lemma translate (z : cocycles X 1) (g h : G) :
    X.ρ g (eval z h) = cochain z g (g * h) := by
  have e := (((homogeneousCochains X).iCycles 1).hom z).property g
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e g) (g * h)
  change X.ρ g (cochain z (g⁻¹ * g) (g⁻¹ * (g * h))) = _ at H
  rw [inv_mul_cancel, inv_mul_cancel_left] at H
  exact H

lemma diff (z : cocycles X 1) (g h : G) :
    cochain z g h = eval z h - eval z g := by
  have e := ConcreteCategory.congr_hom ((homogeneousCochains X).iCycles_d 1 2) z
  change ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).iCycles 1).hom z) = 0 at e
  rw [Subtype.ext_iff, homogeneousCochains.d_apply X 1] at e
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e 1) g) h
  exact sub_eq_zero.mp H

lemma crossed (z : cocycles X 1) (g h : G) :
    eval z (g * h) = eval z g + X.ρ g (eval z h) := by
  rw [translate, diff, add_sub_cancel]

lemma zero_iff (z : cocycles X 1) :
    (π X 1).hom z = 0 ↔ ∃ P : X, ∀ g, eval z g = X.ρ g P - P := by
  let C := homogeneousCochains X
  rw [(pi_properties C).2]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.val 1, fun g => ?_⟩
    have h := DFunLike.ext_iff.mp (a.property g) g
    change X.ρ g (a.val (g⁻¹ * g)) = a.val g at h
    rw [inv_mul_cancel] at h
    have e : (C.iCycles 1).hom ((C.toCycles 0 1).hom a) = (C.d 0 1).hom a :=
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) a
    change ((C.iCycles 1).hom ((C.toCycles 0 1).hom a)).val 1 g = _
    rw [e, homogeneousCochains.d_apply X 0, h]
    rfl
  · rintro ⟨P, hP⟩
    let f : C(G, X) := eval z + ContinuousMap.const G P
    have hf (g : G) : f g = X.ρ g P := by
      change eval z g + P = _
      rw [hP, sub_add_cancel]
    let a : C.X 0 := ⟨f, by
      intro g
      apply ContinuousMap.ext
      intro x
      change X.ρ g (f (g⁻¹ * x)) = f x
      rw [hf, hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
    refine ⟨a, injective_i C ?_⟩
    change (C.toCycles 0 1 ≫ C.iCycles 1).hom a = _
    rw [C.toCycles_i, Subtype.ext_iff, homogeneousCochains.d_apply X 0]
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change f h - f g = cochain z g h
    rw [diff]
    exact add_sub_add_right_eq_sub _ _ P

def rep (x : continuousCohomology 1 X) : cocycles X 1 :=
  ((pi_properties (homogeneousCochains X)).1 x).choose

lemma pi_rep (x : continuousCohomology 1 X) : (π X 1).hom (rep x) = x :=
  ((pi_properties (homogeneousCochains X)).1 x).choose_spec

lemma eq_of_sub {x y : continuousCohomology 1 X} (P : X)
    (h : ∀ g, eval (rep x) g - eval (rep y) g = X.ρ g P - P) : x = y := by
  have hh : (π X 1).hom (rep x - rep y) = 0 := by
    refine (zero_iff _).2 ⟨P, fun g => ?_⟩
    unfold eval cochain
    rw [map_sub]
    exact h g
  rwa [map_sub, pi_rep, pi_rep, sub_eq_zero] at hh

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology

universe u
variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep ℤ G}

abbrev resCyc (z : cocycles X 1) (φ : H →ₜ* G) :
    cocycles (TopRep.res φ.toMonoidHom X) 1 :=
  (cocyclesMap φ (𝟙 _) 1 (X := X)).hom z

lemma ev_res (z : cocycles X 1) (φ : H →ₜ* G) (g : H) :
    eval (resCyc z φ) g = eval z (φ g) := by
  have hz := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 _) (X := X)) 1) z
  have hb := congrArg (fun c : (homogeneousCochains (TopRep.res φ.toMonoidHom X)).X 1 => c.val 1 g) hz
  change eval (resCyc z φ) g = cochain z (φ 1) (φ g) at hb
  exact hb.trans (congrArg (fun a => cochain z a (φ g)) (map_one φ))

lemma res_zero_iff (z : cocycles X 1) (φ : H →ₜ* G) :
    (ContinuousCohomology.map φ (𝟙 _) (X := X) 1).hom ((π X 1).hom z) = 0 ↔
    ∃ P : X, ∀ g, eval z (φ g) = X.ρ (φ g) P - P := by
  have e : (ContinuousCohomology.map φ (𝟙 _) 1 (X := X)).hom ((π X 1).hom z) =
      (π (TopRep.res φ.toMonoidHom X) 1).hom (resCyc z φ) := ConcreteCategory.congr_hom (π_map φ (𝟙 _) 1 (X := X)) z
  refine (iff_of_eq (congrArg (fun t => t = 0) e)).trans ?_
  rw [zero_iff]
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨P, fun g => ?_⟩
    exact (ev_res z φ g).symm.trans (hP g)
  · rintro ⟨P,hP⟩
    refine ⟨P, fun g => ?_⟩
    exact (ev_res z φ g).trans (hP g)

lemma local_zero (x : continuousCohomology 1 X) (φ : H →ₜ* G)
    (h : (ContinuousCohomology.map φ (𝟙 _) (X := X) 1).hom x = 0) :
    ∃ P : X, ∀ g, eval (rep x) (φ g) = X.ρ (φ g) P - P := by
  apply (res_zero_iff (rep x) φ).mp
  rwa [pi_rep]

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology

universe u
variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep ℤ G}


universe w
lemma intoCycles {C : CochainComplex (TopModuleCat.{w} ℤ) ℕ}
    (x : C.X 1) (h : (C.d 1 2).hom x = 0) :
    ∃ z : C.cycles 1, (C.iCycles 1).hom z = x := by
  let a := C.cyclesIsKernel 1 2 (by simp)
  let b := TopModuleCat.isLimitKer (C.d 1 2)
  let e := b.conePointUniqueUpToIso a
  have he : e.hom ≫ C.iCycles 1 = TopModuleCat.kerι (C.d 1 2) :=
    b.conePointUniqueUpToIso_hom_comp a WalkingParallelPair.zero
  let kx : TopModuleCat.ker (C.d 1 2) := ⟨x, h⟩
  exact ⟨e.hom.hom kx, ConcreteCategory.congr_hom he kx⟩

lemma of_crossed (f : C(G, X)) (hf : ∀ g h, f (g * h) = f g + X.ρ g (f h)) :
    ∃ z : cocycles X 1, ∀ g : G, eval z g = f g := by
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [one_mul, map_one X.ρ] at h
    change f 1 = f 1 + f 1 at h
    exact (left_eq_add.mp h)
  let v : C(G, C(G, X)) := ContinuousMap.const G f - ContinuousMap.const'.comp f
  have hv (g h : G) : v g h = f h - f g := rfl
  let D := homogeneousCochains X
  let c : D.X 1 := ⟨v, by
    intro a
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change X.ρ a (v (a⁻¹ * g) (a⁻¹ * h)) = v g h
    rw [hv, hv, map_sub]
    have u (b : G) : X.ρ a (f (a⁻¹ * b)) = f b - f a := by
      have h := hf a (a⁻¹ * b)
      rw [mul_inv_cancel_left] at h
      exact (eq_sub_of_add_eq' h.symm)
    rw [u, u, sub_sub_sub_cancel_right]⟩
  have hz : (D.d 1 2).hom c = 0 := by
    rw [Subtype.ext_iff, homogeneousCochains.d_apply X 1]
    apply ContinuousMap.ext
    intro a
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change v g h - (v a h - v a g) = 0
    rw [hv, hv, hv]
    abel
  obtain ⟨z,hz⟩ := intoCycles c hz
  refine ⟨z, fun g => ?_⟩
  change ((D.iCycles 1).hom z).val 1 g = _
  rw [hz]
  change v 1 g = _
  rw [hv, h1, sub_zero]

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology
open Field

local instance {K : Type*} [Field K] : CoeFun (absoluteGaloisGroup K)
    (fun _ => AlgebraicClosure K → AlgebraicClosure K) :=
  ⟨fun g => g.toAlgHom⟩

universe u v
section
variable {K L : Type*} [Field K] [Field L]
/-- The embedding used by Mathlib to restrict automorphisms. -/
def lift (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom


lemma lift_base (f : K →+* L) (x : K) :
    lift f (algebraMap K _ x) = algebraMap L _ (f x) := by
  let := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

lemma lift_action (f : K →+* L) (g : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    lift f (absoluteGaloisGroup.map f g x) = g (lift f x) := by
  let := f.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let := i.toAlgebra
  exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

end

section
variable {K L : Type u} {M : Type v} [Field K] [Field L] [Field M]

lemma conjugate (i j : AlgebraicClosure K →+* AlgebraicClosure M)
    (h : ∀ x : K, i (algebraMap K _ x) = j (algebraMap K _ x)) :
    ∃ τ : absoluteGaloisGroup K, ∀ x, i (τ x) = j x := by
  let := i.toAlgebra
  let := (i.comp (algebraMap K _)).toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) :=
    .of_algebraMap_eq fun _ => rfl
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { j with commutes' := fun x => (h x).symm }
  exact ⟨e.restrictNormal' (AlgebraicClosure K), e.restrictNormal_commutes _⟩

/-- Vanishing after restriction persists under changing the completion model or
the embedding of algebraic closures. The change of lift contributes a coboundary. -/
lemma local_coboundary {A : TopRep ℤ (absoluteGaloisGroup K)}
    (x : continuousCohomology 1 A) (f : K →+* L)
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map f) (𝟙 _) (X := A) 1).hom x = 0)
    (b : L →+* M) (i : AlgebraicClosure K →+* AlgebraicClosure M)
    (hi : ∀ u : K, i (algebraMap K _ u) = algebraMap M _ (b (f u)))
    (r : absoluteGaloisGroup M → absoluteGaloisGroup K)
    (hr : ∀ g u, i (r g u) = g (i u)) :
    ∃ Q : A, ∀ g, eval (rep x) (r g) = A.ρ (r g) Q - Q := by
  obtain ⟨P, hP⟩ := local_zero x (absoluteGaloisGroup.map f) hx
  obtain ⟨τ, hτ⟩ := conjugate i ((lift b).comp (lift f)) (fun u => by
    rw [RingHom.comp_apply, lift_base, lift_base, hi])
  refine ⟨A.ρ τ P - eval (rep x) τ, fun g => ?_⟩
  let σ := absoluteGaloisGroup.map b g
  let s := absoluteGaloisGroup.map f σ
  have he : r g * τ = τ * s := by
    apply AlgEquiv.ext
    intro u
    apply i.injective
    change i (r g (τ u)) = i (τ (absoluteGaloisGroup.map f (absoluteGaloisGroup.map b g) u))
    rw [hr, hτ, hτ, RingHom.comp_apply, RingHom.comp_apply, lift_action, lift_action]
  have hc := congrArg (eval (rep x)) he
  rw [crossed, crossed, show eval (rep x) s = _ from hP σ, map_sub] at hc
  rw [map_sub, ← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp]
  exact (eq_sub_of_add_eq hc).trans (by abel)

end

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology
open Field

local instance {K : Type*} [Field K] : CoeFun (absoluteGaloisGroup K)
    (fun _ => AlgebraicClosure K → AlgebraicClosure K) :=
  ⟨fun g => g.toAlgHom⟩

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

lemma lift_surj (f : K ≃+* L) : Function.Surjective (lift f.toRingHom) := by
  obtain ⟨τ,hτ⟩ := conjugate
    ((lift f.toRingHom).comp (lift f.symm.toRingHom)) (RingHom.id (AlgebraicClosure L))
    (fun u => by rw [RingHom.comp_apply, lift_base, lift_base]; simp)
  exact fun x => ⟨lift f.symm.toRingHom (τ x), hτ x⟩

def acEquiv (f : K ≃+* L) : AlgebraicClosure K ≃+* AlgebraicClosure L :=
  RingEquiv.ofBijective (lift f.toRingHom) ⟨(lift f.toRingHom).injective, lift_surj f⟩

lemma ac_base (f : K ≃+* L) (x : K) :
    acEquiv f (algebraMap K _ x) = algebraMap L _ (f x) :=
  lift_base f.toRingHom x

lemma gsurj (f : K ≃+* L) :
    Function.Surjective (absoluteGaloisGroup.map f.toRingHom) := by
  intro σ
  let i := acEquiv f
  let e := (i.symm.trans σ.toRingEquiv).trans i
  have he (y : L) : e (algebraMap L _ y) = algebraMap L _ y := by
    obtain ⟨x, rfl⟩ := f.surjective y
    have ht : i (algebraMap K _ x) = algebraMap L _ (f x) := ac_base f x
    change i (σ.toRingEquiv (i.symm _)) = _
    rw [← ht, RingEquiv.symm_apply_apply]
    exact congrArg i (σ.commutes x)
  let τ : absoluteGaloisGroup L := AlgEquiv.ofRingEquiv he
  refine ⟨τ, ?_⟩
  apply AlgEquiv.ext
  intro x
  apply (lift f.toRingHom).injective
  change lift f.toRingHom (absoluteGaloisGroup.map f.toRingHom τ x) = lift f.toRingHom (σ x)
  rw [lift_action]
  change i (σ.toRingEquiv (i.symm (i x))) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep.{u} ℤ G} {Y : TopRep.{v} ℤ H} {φ : H →ₜ* G}

/-- A change of coefficients, equivariant along a surjective homomorphism.
    The groups and their modules need not have the same universe. -/
structure Transport (φ : H →ₜ* G) (X : TopRep.{u} ℤ G) (Y : TopRep.{v} ℤ H) where
  onto : Function.Surjective φ
  pt : X ≃+ Y
  cont : Continuous pt
  equivariant : ∀ g x, pt (X.ρ (φ g) x) = Y.ρ g (pt x)

namespace Transport
variable (T : Transport φ X Y)

/-- Transport an actual continuous crossed homomorphism. -/
lemma exists_cycle (z : cocycles X 1) :
    ∃ w : cocycles Y 1, ∀ g : H, eval w g = T.pt (eval z (φ g)) := by
  let c : C(H, Y) :=
    ⟨fun g => T.pt (eval z (φ g)), T.cont.comp ((eval z).continuous.comp φ.continuous)⟩
  apply of_crossed c
  intro g h
  change T.pt (eval z (φ (g * h))) = T.pt (eval z (φ g)) + Y.ρ g (T.pt (eval z (φ h)))
  rw [map_mul, crossed, map_add, T.equivariant]

def move (z : cocycles X 1) : cocycles Y 1 := (T.exists_cycle z).choose

lemma ev_move (z : cocycles X 1) (g : H) :
    eval (T.move z) g = T.pt (eval z (φ g)) :=
  (T.exists_cycle z).choose_spec g

def forward (x : continuousCohomology 1 X) : continuousCohomology 1 Y :=
  (π Y 1).hom (T.move (rep x))

lemma injective : Function.Injective T.forward := by
  intro x y h
  have hz : (π Y 1).hom (T.move (rep x) - T.move (rep y)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨P,hP⟩ := (zero_iff _).mp hz
  apply eq_of_sub (T.pt.symm P)
  intro g
  obtain ⟨a, rfl⟩ := T.onto g
  apply T.pt.injective
  rw [map_sub, map_sub, T.equivariant, T.pt.apply_symm_apply, ← T.ev_move, ← T.ev_move]
  specialize hP a
  unfold eval cochain at hP
  rw [map_sub] at hP
  exact hP

lemma local_of_coboundary {J : Type v} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (x : continuousCohomology 1 X) (ψ : J →ₜ* H) (P : X)
    (hP : ∀ g, eval (rep x) (φ (ψ g)) = X.ρ (φ (ψ g)) P - P) :
    (ContinuousCohomology.map ψ (𝟙 _) (X := Y) 1).hom (T.forward x) = 0 := by
  apply (res_zero_iff _ ψ).mpr
  refine ⟨T.pt P, fun g => ?_⟩
  rw [T.ev_move, hP, map_sub, T.equivariant]

end Transport

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology
open Field

local instance {K : Type*} [Field K] : CoeFun (absoluteGaloisGroup K)
    (fun _ => AlgebraicClosure K → AlgebraicClosure K) :=
  ⟨fun g => g.toAlgHom⟩

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

variable (f : K ≃+* L)
  {X : TopRep.{u} ℤ (absoluteGaloisGroup K)}
  {Y : TopRep.{v} ℤ (absoluteGaloisGroup L)}
  (T : Transport (absoluteGaloisGroup.map f.toRingHom) X Y)

lemma localAlong {A : Type u} {B : Type v} [Field A] [Field B]
    (a : K →+* A) (b : L →+* B)
    (c : A →+* B) (hc : ∀ x, b (f x) = c (a x))
    (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map a) (𝟙 _) (X := X) 1).hom x = 0) :
    (ContinuousCohomology.map (absoluteGaloisGroup.map b) (𝟙 _) (X := Y) 1).hom
        (T.forward x) = 0 := by
  let i := (lift b).comp (lift f.toRingHom)
  let r := fun g => absoluteGaloisGroup.map f.toRingHom (absoluteGaloisGroup.map b g)
  have hbase (t : K) : i (algebraMap K _ t) = algebraMap B _ (c (a t)) := by
    unfold i
    rw [RingHom.comp_apply, lift_base, lift_base, ← hc]
    rfl
  have hact (g : absoluteGaloisGroup B) (t : AlgebraicClosure K) :
      i (r g t) = g (i t) := by
    unfold r i
    rw [RingHom.comp_apply, lift_action, lift_action]
    rfl
  obtain ⟨P, hP⟩ := local_coboundary x a hx c i hbase r hact
  exact T.local_of_coboundary x _ P hP

/-- All specified overfield restrictions remain trivial if their local models
have compatible embeddings, even with unrelated choices of algebraic closures. -/
lemma transportSha {I J : Type*} (A : I → Type u) (B : J → Type v)
    [∀ i, Field (A i)] [∀ i, Algebra K (A i)]
    [∀ j, Field (B j)] [∀ j, Algebra L (B j)]
    (links : ∀ j, ∃ i, ∃ c : A i →+* B j,
      ∀ t, algebraMap L (B j) (f t) = c (algebraMap K (A i) t))
    (x : continuousCohomology 1 X)
    (hx : x ∈ tateShafarevich (K := K) A X 1) :
    T.forward x ∈ tateShafarevich (K := L) B Y 1 := by
  rw [mem_tateShafarevich] at hx ⊢
  intro j
  obtain ⟨i,c,hc⟩ := links j
  exact localAlong f T _ _ c hc x (hx i)

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open NumberField IsDedekindDomain
open scoped NumberField

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L] [NumberField K] [NumberField L]

omit [NumberField K] [NumberField L] in
lemma archLink (f : K ≃+* L) (w : InfinitePlace L) :
    ∃ v : InfinitePlace K, ∃ c : v.Completion →+* w.Completion,
      ∀ t, algebraMap L w.Completion (f t) = c (algebraMap K v.Completion t) := by
  let : Algebra K L := f.toRingHom.toAlgebra
  let v := w.comap (algebraMap K L)
  let : w.LiesOver v := ⟨rfl⟩
  refine ⟨v, AbsoluteValue.Completion.map v.1 w.1, fun t => ?_⟩
  exact (AbsoluteValue.Completion.map_coe v.1 w.1 (WithAbs.toAbs v.1 t)).symm

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open NumberField IsDedekindDomain
open scoped NumberField

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L] [NumberField K] [NumberField L]

lemma adicLink (f : K ≃+* L) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : HeightOneSpectrum (𝓞 K),
    ∃ c : v.adicCompletion K →+* w.adicCompletion L,
    ∀ t, algebraMap L (w.adicCompletion L) (f t) = c (algebraMap K (v.adicCompletion K) t) := by
  let : Algebra K L := f.toRingHom.toAlgebra
  let v := w.under (𝓞 K)
  let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let i := algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L))
  have hi : Continuous i := (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L v w).continuous
  let m := UniformSpace.Completion.mapRingHom i hi
  let ek := HeightOneSpectrum.adicCompletion.equiv K v
  let el := HeightOneSpectrum.adicCompletion.equiv L w
  refine ⟨v, el.symm.toRingHom.comp (m.comp ek.toRingHom), fun t => ?_⟩
  apply el.injective
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  exact (UniformSpace.Completion.mapRingHom_coe hi (WithVal.toVal (v.valuation K) t)).symm

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open CategoryTheory CategoryTheory.Limits TopRep ContinuousCohomology
open NumberField IsDedekindDomain
open scoped NumberField

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L] [NumberField K] [NumberField L]

open Field

/-- Exactly the intersection used in the BSD hypotheses, without the
irrelevant height, regulator and period let-bindings. -/
abbrev Both (K : Type u) [Field K] [NumberField K]
    (X : TopRep.{u} ℤ (absoluteGaloisGroup K)) :=
  tateShafarevich (fun v : InfinitePlace K => v.Completion) X 1 ⊓
    tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) X 1

lemma bothFinite (f : K ≃+* L) {X : TopRep.{u} ℤ (absoluteGaloisGroup K)}
    {Y : TopRep.{v} ℤ (absoluteGaloisGroup L)}
    (T : Transport (absoluteGaloisGroup.map f.toRingHom) X Y)
    (h : Finite (Both L Y)) : Finite (Both K X) := by
  have good (x : Both K X) : T.forward x.val ∈ Both L Y := by
    constructor
    · exact transportSha f T (fun v : InfinitePlace K => v.Completion)
        (fun w : InfinitePlace L => w.Completion) (archLink f) x.val x.prop.1
    · exact transportSha f T (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
        (fun w : HeightOneSpectrum (𝓞 L) => w.adicCompletion L) (adicLink f) x.val x.prop.2
  let i : Both K X → Both L Y := fun x => ⟨_, good x⟩
  exact Finite.of_injective i (fun _ _ hxy => Subtype.ext (T.injective (congrArg Subtype.val hxy)))

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open WeierstrassCurve WeierstrassCurve.Affine

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

lemma pointIso [DecidableEq K] [DecidableEq L] (f : K ≃+* L)
    (E : WeierstrassCurve.Affine K) (D : WeierstrassCurve.Affine L)
    (hd : E.map f.toRingHom = D) :
    ∃ p : E.Point ≃+ D.Point, ∀ (x y : K) (h : E.Nonsingular x y),
      ∃ h' : D.Nonsingular (f x) (f y), p (.some x y h) = .some (f x) (f y) h' := by
  subst D
  let : Algebra K L := f.toRingHom.toAlgebra
  let m : E.Point →+ (E.map f.toRingHom).Point :=
    Point.map (W' := E) (Algebra.ofId K L)
  have hm : Function.Bijective m := by
    refine ⟨Point.map_injective (W' := E) (Algebra.ofId K L), ?_⟩
    rintro (_ | ⟨x,y,h⟩)
    · exact ⟨0, rfl⟩
    obtain ⟨a, rfl⟩ := f.surjective x
    obtain ⟨b, rfl⟩ := f.surjective y
    have h0 : E.Nonsingular a b := (E.map_nonsingular f.toRingHom.injective a b).mp h
    exact ⟨.some a b h0, rfl⟩
  exact ⟨AddEquiv.ofBijective m hm, fun x y h =>
          ⟨(E.map_nonsingular f.toRingHom.injective x y).mpr h, rfl⟩⟩

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open WeierstrassCurve WeierstrassCurve.Affine

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]
open Field
/-- The discrete absolute-Galois representation on geometric points,
with exactly the action of the statement. -/
def pointsRep (E : WeierstrassCurve.Affine K) :
    TopRep.{u} ℤ (absoluteGaloisGroup K) :=
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let act := fun σ : Field.absoluteGaloisGroup K =>
    (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure K)).Point →+
        (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
      (E.baseChange (AlgebraicClosure K)).Point →L[ℤ] (E.baseChange (AlgebraicClosure K)).Point)
  TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
    (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))

lemma geomCurve (f : K ≃+* L) (E : WeierstrassCurve.Affine K) :
    (E.baseChange (AlgebraicClosure K)).map (acEquiv f).toRingHom =
      (E.map f.toRingHom).baseChange (AlgebraicClosure L) := by
  change (WeierstrassCurve.map E (algebraMap K (AlgebraicClosure K))).map _ =
    (WeierstrassCurve.map E f.toRingHom).map (algebraMap L (AlgebraicClosure L))
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  apply congrArg (WeierstrassCurve.map E)
  exact RingHom.ext (ac_base f)

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

open WeierstrassCurve WeierstrassCurve.Affine

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]
open Field
lemma geomTransport (f : K ≃+* L) (E : WeierstrassCurve.Affine K) :
    Nonempty (Transport (absoluteGaloisGroup.map f.toRingHom)
        (pointsRep E) (pointsRep (E.map f.toRingHom))) := by
  let D := E.map f.toRingHom
  let φ := absoluteGaloisGroup.map f.toRingHom
  obtain ⟨p,hp⟩ := pointIso (acEquiv f) _ _ (geomCurve f E)
  refine ⟨⟨gsurj f, p, ?_, ?_⟩⟩
  · let : DiscreteTopology (pointsRep E) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  change ∀ (σ : absoluteGaloisGroup L) (P : (E.baseChange (AlgebraicClosure K)).Point),
    p (Point.map (W' := E) (φ σ).toAlgHom P) =
      Point.map (W' := D) σ.toAlgHom (p P)
  rintro σ (_ | ⟨x,y,h⟩)
  · change p (Point.map _ 0) = Point.map _ (p 0)
    rw [map_zero, map_zero, map_zero]
  obtain ⟨h',e⟩ := hp x y h
  rw [e, Point.map_some, Point.map_some]
  obtain ⟨h'',e'⟩ := hp ((φ σ).toAlgHom x) ((φ σ).toAlgHom y) _
  rw [e', Point.some.injEq]
  exact ⟨lift_action f.toRingHom σ x, lift_action f.toRingHom σ y⟩

end ShaTransfer
end

noncomputable section
open Classical Finset
namespace ShaTransfer

universe u v

/-- The finiteness hypothesis, with a fixed field universe. -/
def ShaAll : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
    Finite (Both K (pointsRep E))

/-- A genuine change of universe. Crucially we transport not just global
    points but also local vanishing in continuous degree-one cohomology. -/
theorem downUp (h : ShaAll.{v}) : ShaAll.{u} := by
  intro K _ _ _ E _ _
  let : Small.{v} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let L := Shrink.{v} K
  let f : K ≃+* L := (Shrink.ringEquiv.{v} K).symm
  let : NumberField L := NumberField.of_ringEquiv K L f
  let D := E.map f.toRingHom
  obtain ⟨e, _⟩ := pointIso f E D rfl
  have : Module.Finite ℤ D.Point :=
    Module.Finite.of_surjective e.toIntLinearEquiv.toLinearMap e.surjective
  obtain ⟨T⟩ := geomTransport f E
  exact bothFinite f T (h L D)

end ShaTransfer
end

/-
The standalone goal generalises the explicitly written level u_1 before
Type* allocates its own fresh level. Keep them independent (u_1 and u_2).
This is stronger than letting Type* supply the level named by the conclusion.
-/
universe u_1

theorem Conjectures.Bsd.PortRankLowerShaNumberField : (by
  classical
  exact
    (let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ pointRank E) →
    (∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
    let h := fun P : E.Point => Filter.atTop.limUnder fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n
    let B := Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)
    let reg := |(Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det|
    letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup K =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure K)).Point →+ (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure K)).Point →L[ℤ] (E.baseChange (AlgebraicClosure K)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup K) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.adicCompletion K) rep 1
    let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
        (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat
    let Ω : ℝ := (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) *
      ∏ v : NumberField.InfinitePlace K,
        if hv : v.IsReal then
          2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
        else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹
    let factor := fun (R : Type _) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (F : Type _) [Field F] [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve.Projective R) =>
      let U : Set (W.baseChange F).toProjective.Point :=
        {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R F (q i)⟧ ∧
          (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))}
      Nat.card (Set.range fun P : (W.baseChange F).toProjective.Point => Set.image (P + ·) U)
    let T := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      factor ↥(v.adicCompletionIntegers K) (v.adicCompletion K)
        (((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).integralModel (v.adicCompletionIntegers K)).toProjective
    Finite S) →
    ((let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
      IsLFunction E L → ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ pointRank E) ∧
    (∀ (K : Type u_1) [Field K] [NumberField K] [DecidableEq K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
    let h := fun P : E.Point => Filter.atTop.limUnder fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n
    let B := Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)
    let reg := |(Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det|
    letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup K =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure K)).Point →+ (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure K)).Point →L[ℤ] (E.baseChange (AlgebraicClosure K)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup K) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.adicCompletion K) rep 1
    let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
        (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat
    let Ω : ℝ := (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) *
      ∏ v : NumberField.InfinitePlace K,
        if hv : v.IsReal then
          2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
        else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹
    let factor := fun (R : Type _) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (F : Type _) [Field F] [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve.Projective R) =>
      let U : Set (W.baseChange F).toProjective.Point :=
        {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R F (q i)⟧ ∧
          (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))}
      Nat.card (Set.range fun P : (W.baseChange F).toProjective.Point => Set.image (P + ·) U)
    let T := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      factor ↥(v.adicCompletionIntegers K) (v.adicCompletion K)
        (((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).integralModel (v.adicCompletionIntegers K)).toProjective
    Finite S))) := by
  intro lower sha
  exact ⟨lower, ShaTransfer.downUp sha⟩
