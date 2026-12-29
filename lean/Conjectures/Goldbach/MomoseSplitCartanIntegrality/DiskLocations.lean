import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskPoints
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspEvaluation
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PlaceFibres
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspSeparation

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.DiskLocations in the Goldbach archive (Apache-2.0).

section DiskPointEval

/-!
Compatibility with both evaluations of the classical Laurent pair.
The residue of every function in the two-cusp ring is determined already
by the residues of the one-cusp functions, including at nonrational points.
-/

open CuspField Curve
open scoped Classical
noncomputable section
namespace DiskPoint

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  (D : Model p K) (r : Relation p D.x D.y)
  {z : ℂ_[ℓ]} (hz₀ : z ≠ 0) (hz : ‖z‖ < 1)

theorem evalAffine_comp : D.evalAffine r hz₀ hz = (D.evalR r hz₀ hz).comp (affineMap D r) :=
  AlgHom.ext fun _ => rfl

theorem evalR_closed {f : D.o.affineRing} (hf : f ≠ 0) (he : D.evalAffine r hz₀ hz f = 0) :
    ∃ (P : Closed D) (ι : P.F →ₐ[ℚ] ℂ_[ℓ]),
      (∀ g, ι (P.evalR g) = D.evalR r hz₀ hz g) ∧
      (∀ g, ι (P.evalA r g) = D.evalAffine r hz₀ hz g) ∧
      (D.evalAffine r hz₀ hz).range = ι.range ∧ (D.evalR r hz₀ hz).range = ι.range := by
  obtain ⟨P, ι, hv⟩ := exists_closed_affine D r (D.evalR r hz₀ hz) hf he
  refine ⟨P, ι, hv, fun g => hv (affineMap D r g), ?_⟩
  rw [evalAffine_comp]
  exact closed_images D r _ P ι hv

variable (hJ : D.e D.x = PhiPrime.JOver ℚ)

include hJ in
theorem j_algebraic {f : D.o.affineRing} (hf : f ≠ 0) (he : D.evalAffine r hz₀ hz f = 0) :
    IsAlgebraic ℚ (TateUnit.j z) ∧ IsAlgebraic ℚ (TateUnit.j (z ^ p)) := by
  have hx : D.evalR r hz₀ hz (xR D) = TateUnit.j z := D.evalR_x r hz₀ hz hJ
  have hy : D.evalR r hz₀ hz (yR D r) = TateUnit.j (z ^ p) := D.evalR_y r hz₀ hz hJ
  rw [← hx, ← hy]
  exact ⟨algebraic_of_zero D r (D.evalR r hz₀ hz) hf he _,
    algebraic_of_zero D r (D.evalR r hz₀ hz) hf he _⟩

include hJ in
theorem rational_of_eval (hΦ : r.poly = PhiPrime.Φ p) {a b : ℚ}
    (ha : TateUnit.j z = algebraMap ℚ ℂ_[ℓ] a)
    (hb : TateUnit.j (z ^ p) = algebraMap ℚ ℂ_[ℓ] b) :
    ∃ P : Closed D, P.pt.deg = 1 ∧ P.pt ∈ fibre ℚ D.x a ∧ P.pt ∈ fibre ℚ D.y b ∧
      P.pt.1 (D.delta r) = 1 ∧
      ∀ f : D.R, D.evalR r hz₀ hz f = algebraMap ℚ ℂ_[ℓ] (P.pt.value f) :=
  rational_disk D r hΦ _ hz₀ hz (D.evalR_x r hz₀ hz hJ) (D.evalR_y r hz₀ hz hJ) ha hb

include hJ in
theorem rational_of_evalOther (hΦ : r.poly = PhiPrime.Φ p) {a b : ℚ}
    (ha : TateUnit.j z = algebraMap ℚ ℂ_[ℓ] a)
    (hb : TateUnit.j (z ^ p) = algebraMap ℚ ℂ_[ℓ] b) :
    ∃ P : Closed D, P.pt.deg = 1 ∧ P.pt ∈ fibre ℚ D.x b ∧ P.pt ∈ fibre ℚ D.y a ∧
      P.pt.1 (D.delta r) = 1 ∧
      ∀ f : D.R, D.evalOtherR r hz₀ hz f = algebraMap ℚ ℂ_[ℓ] (P.pt.value f) := by
  have hx : D.evalOtherR r hz₀ hz (xR D) = TateUnit.j (z ^ p) := D.evalOtherR_x r hz₀ hz hJ
  have hy : D.evalOtherR r hz₀ hz (yR D r) = TateUnit.j z := D.evalOtherR_y r hz₀ hz hJ
  obtain ⟨hu, hv⟩ := PhiDisk.params_ok ℓ p hz₀ hz _ (Multiset.mem_cons_self _ _)
  exact rational_place D r _ (deltaR_ne_zero_tate D r hΦ _ hu hv hx) (hx.trans hb) (hy.trans ha)

namespace Closed

variable {D} (P : Closed D)

theorem lift_affine {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (e : D.R →ₐ[ℚ] Ω) (ι : P.F →ₐ[ℚ] Ω)
    (h : ∀ f, e (affineMap D r f) = ι (P.evalA r f)) :
    ∀ f, e f = ι (P.evalR f) := by
  obtain ⟨a, ha, h0, _⟩ := P.exists_zero r
  have hz : e (affineMap D r a) = 0 := by rw [h, h0, map_zero]
  obtain ⟨Q, τ, he⟩ := exists_closed_affine D r e ha hz
  have hpq : Q = P := by
    apply Q.eq_of_vanishing r P
    intro f hf
    apply ι.injective
    have ht : τ (Q.evalA r f) = ι (P.evalA r f) :=
      (he (affineMap D r f)).trans (h f)
    rw [hf, map_zero] at ht
    exact ht.symm.trans (map_zero ι).symm
  subst Q
  have ht : τ = ι := by
    apply AlgHom.ext
    intro b
    obtain ⟨f, rfl⟩ := P.evalA_surjective r b
    exact (he _).trans (h f)
  subst τ
  exact fun f => (he f).symm

include hJ in
theorem onDisk_of_affine (ι : P.F →ₐ[ℚ] ℂ_[ℓ])
    (he : ∀ f, D.evalAffine r hz₀ hz f = ι (P.evalA r f)) :
    OnDisk p (ι P.first) (ι (P.second r)) := by
  have h := P.lift_affine r (D.evalR r hz₀ hz) ι he
  have hx : D.evalR r hz₀ hz (xR D) = TateUnit.j z := D.evalR_x r hz₀ hz hJ
  have hy : D.evalR r hz₀ hz (yR D r) = TateUnit.j (z ^ p) := D.evalR_y r hz₀ hz hJ
  exact ⟨z, hz₀, hz, hx.symm.trans (h _), hy.symm.trans (h _)⟩

include hJ in
theorem evalR_of_pair (hΦ : r.poly = PhiPrime.Φ p) (ι : P.F →ₐ[ℚ] ℂ_[ℓ])
    (hx : TateUnit.j z = ι P.first) (hy : TateUnit.j (z ^ p) = ι (P.second r)) :
    D.evalR r hz₀ hz = ι.comp P.evalR := by
  have hx' : D.evalR r hz₀ hz (xR D) = TateUnit.j z := D.evalR_x r hz₀ hz hJ
  have hy' : D.evalR r hz₀ hz (yR D r) = TateUnit.j (z ^ p) := D.evalR_y r hz₀ hz hJ
  exact eval_ext D r _ _ (deltaR_ne_zero_tate D r hΦ _ hz₀ hz hx')
    (hx'.trans hx) (hy'.trans hy)

include hJ in
theorem evalAffine_of_pair (hΦ : r.poly = PhiPrime.Φ p) (ι : P.F →ₐ[ℚ] ℂ_[ℓ])
    (hx : TateUnit.j z = ι P.first) (hy : TateUnit.j (z ^ p) = ι (P.second r)) :
    D.evalAffine r hz₀ hz = ι.comp (P.evalA r) := by
  rw [evalAffine_comp, P.evalR_of_pair r hz₀ hz hJ hΦ ι hx hy]
  exact AlgHom.ext fun _ => rfl

end Closed

end DiskPoint
end

end DiskPointEval

section DiskLocations

/-! Rational closed points that occur in the chosen cusp disk. -/

open Curve ColemanLog CuspField DiskPoint
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y)

def located (P : Place ℚ K) (z : Disk ℓ) : Prop :=
  (P = D.o ∧ z = origin ℓ) ∨
  (P ≠ D.o ∧ P.1 D.x ≤ 1 ∧ ∃ hz : z.val ≠ 0,
    ∀ a : D.o.affineRing, D.evalAffine r hz z.property a = 0 ↔ P.1 (a : K) < 1)

theorem located_origin (z : Disk ℓ) : located D r D.o z ↔ z = origin ℓ := by
  simp [located]

theorem located_zero (P : Place ℚ K) : located D r P (origin ℓ) ↔ P = D.o := by
  simp [located,origin]

theorem located_regular {P : Place ℚ K} {z : Disk ℓ} (hz : located D r P z)
    (hne : z.val ≠ 0) :
    P ≠ D.o ∧ P.1 D.x ≤ 1 ∧
      ∀ a : D.o.affineRing, D.evalAffine r hne z.property a = 0 ↔ P.1 (a : K) < 1 := by
  rcases hz with ⟨_,rfl⟩|⟨hp,hx,_,he⟩
  · exact (hne rfl).elim
  exact ⟨hp,hx,he⟩

theorem located_unique {P Q : Place ℚ K} {z : Disk ℓ}
    (hP : located D r P z) (hQ : located D r Q z) : P = Q := by
  by_cases he : z.val = 0
  · have hz : z = origin ℓ := Subtype.ext he
    subst z
    exact ((located_zero D r P).mp hP).trans ((located_zero D r Q).mp hQ).symm
  obtain ⟨_,hp,hp'⟩ := located_regular D r hP he
  obtain ⟨hn,_,hq⟩ := located_regular D r hQ he
  let R : Closed D := ⟨P,hp⟩
  exact R.point_eq_of_vanishing r hn
    (fun a ha => (hq a).mp ((hp' a).mpr ((R.evalA_zero_iff r a).mp ha)))

theorem located_closed (P : Closed D) {z : Disk ℓ} :
    located D r P.pt z ↔ ∃ hz : z.val ≠ 0,
      ∀ a : D.o.affineRing, D.evalAffine r hz z.property a = 0 ↔ P.pt.1 (a : K) < 1 := by
  exact ⟨fun h => (h.resolve_left (fun he => (P.off_cusps r).1 he.1)).2.2,
    fun h => Or.inr ⟨(P.off_cusps r).1,P.regular,h⟩⟩

def localGeometric (P : Closed D) (ℓ : ℕ) [Fact ℓ.Prime]
    (z : {z : Disk ℓ // located D r P.pt z}) : P.Geometric ℂ_[ℓ] :=
  let h := (located_closed D r P).mp z.property
  ⟨D.evalAffine r h.choose z.val.property,h.choose_spec⟩

theorem localGeometric_injective (P : Closed D) (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Injective (localGeometric D r P ℓ) := by
  intro x y h
  have he := congrArg Subtype.val h
  have hx := (located_closed D r P).mp x.property
  have hy := (located_closed D r P).mp y.property
  exact Subtype.ext (Subtype.ext ((D.evalAffine_eq_iff r hx.choose x.val.property
    hy.choose y.val.property).mp he))

include r in
theorem geomFinite (P : Closed D) (ℓ : ℕ) [Fact ℓ.Prime] : Finite (P.Geometric ℂ_[ℓ]) := by
  haveI := D.functionField r
  exact Nat.finite_of_card_ne_zero
    (by rw [P.card_geometric r ℂ_[ℓ]];exact P.pt.deg_pos.ne')

theorem located_finite (P : Place ℚ K) (ℓ : ℕ) [Fact ℓ.Prime] :
    {z : Disk ℓ | located D r P z}.Finite := by
  by_cases he : P = D.o
  · subst P
    simp [located_origin]
  by_cases h : P.1 D.x ≤ 1
  · let R : Closed D := ⟨P,h⟩
    haveI := geomFinite D r R ℓ
    exact Set.finite_coe_iff.mp
      (Finite.of_injective (localGeometric D r R ℓ) (localGeometric_injective D r R ℓ))
  simp [located,he,h]

def sites (P : Place ℚ K) (ℓ : ℕ) [Fact ℓ.Prime] : Finset (Disk ℓ) :=
  (located_finite D r P ℓ).toFinset

theorem mem_sites {P : Place ℚ K} {z : Disk ℓ} :
    z ∈ sites D r P ℓ ↔ located D r P z :=
  Set.Finite.mem_toFinset _

theorem sites_card (P : Place ℚ K) (ℓ : ℕ) [Fact ℓ.Prime] :
    (sites D r P ℓ).card ≤ P.deg := by
  by_cases h : P.1 D.x ≤ 1
  · let R : Closed D := ⟨P,h⟩
    haveI := geomFinite D r R ℓ
    have hi := Nat.card_le_card_of_injective _ (localGeometric_injective D r R ℓ)
    rw [R.card_geometric r ℂ_[ℓ]] at hi
    rw [sites,←Set.ncard_eq_toFinset_card _ (located_finite D r P ℓ)]
    exact hi
  have he : sites D r P ℓ ⊆ {origin ℓ} := by
    intro z hz
    exact Finset.mem_singleton.mpr (((mem_sites D r).mp hz).resolve_right
      (fun hc => h hc.2.1)).2
  haveI := D.functionField r
  exact (Finset.card_le_card he).trans (by rw [Finset.card_singleton];exact P.deg_pos)

def fibres (ℓ : ℕ) [Fact ℓ.Prime] : Fibres D.o ℓ where
  atPoint P := sites D r P ℓ
  atOrigin := by ext z;rw [mem_sites,located_origin,Finset.mem_singleton]
  unique h₁ h₂ := located_unique D r ((mem_sites D r).mp h₁) ((mem_sites D r).mp h₂)
  size P := sites_card D r P ℓ

theorem mem_fibres {P : Place ℚ K} {z : Disk ℓ} :
    z ∈ (fibres D r ℓ).atPoint P ↔ located D r P z :=
  mem_sites D r

end CuspZeros

end
end DiskLocations

section DiskComplete

/-! Full fibres have a point for every embedding of the residue field. -/

open Curve ColemanLog CuspField DiskPoint
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y) (P : Closed D)

theorem fibre_bijective (h : ((fibres D r ℓ).atPoint P.pt).card = P.pt.deg) :
    Function.Bijective (localGeometric D r P ℓ) := by
  haveI := geomFinite D r P ℓ
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨localGeometric_injective D r P ℓ,?_⟩
  change (sites D r P.pt ℓ).card = P.pt.deg at h
  rw [sites,←Set.ncard_eq_toFinset_card _ (located_finite D r P.pt ℓ)] at h
  rw [P.card_geometric r ℂ_[ℓ]]
  exact h

theorem all_on_disk (hJ : D.e D.x = PhiPrime.JOver ℚ)
    (h : ((fibres D r ℓ).atPoint P.pt).card = P.pt.deg) :
    P.AllOnDisk r ℓ := by
  intro ι
  obtain ⟨z,hz⟩ := (fibre_bijective D r P h).2 (P.geometric r ℂ_[ℓ] ι)
  have he := (located_closed D r P).mp z.property
  apply P.onDisk_of_affine r he.choose z.val.property hJ ι
  intro f
  exact congrArg (fun v : P.Geometric ℂ_[ℓ] => v.val f) hz

def indexEquiv (h : ((fibres D r ℓ).atPoint P.pt).card = P.pt.deg) :
    (P.F →ₐ[ℚ] ℂ_[ℓ]) ≃ {z : Disk ℓ // located D r P.pt z} :=
  (P.geometricEquiv r ℂ_[ℓ]).trans (Equiv.ofBijective _ (fibre_bijective D r P h)).symm

theorem index_coe (hJ : D.e D.x = PhiPrime.JOver ℚ)
    (h : ((fibres D r ℓ).atPoint P.pt).card = P.pt.deg) (ι : P.F →ₐ[ℚ] ℂ_[ℓ]) :
    (indexEquiv D r P h ι).val.val = P.parameter r (all_on_disk D r P hJ h) ι := by
  let z := indexEquiv D r P h ι
  have he := (located_closed D r P).mp z.property
  have hh : localGeometric D r P ℓ z = P.geometric r ℂ_[ℓ] ι := by
    exact (Equiv.ofBijective _ (fibre_bijective D r P h)).apply_symm_apply _
  have hl : ∀ f, D.evalAffine r he.choose z.val.property f = ι (P.evalA r f) :=
    fun f => congrArg (fun v : P.Geometric ℂ_[ℓ] => v.val f) hh
  exact (P.parameter_eq r _ ι he.choose z.val.property
    ((D.evalR_x r he.choose z.val.property hJ).symm.trans
      (P.lift_affine r (D.evalR r he.choose z.val.property) ι hl (xR D)))).symm

theorem full_of_nonzero {o : Place ℚ K} {S : Fibres o ℓ} {E : Curve.Divisor ℚ K}
    {ρ : ℝ} (hE : 0 ≤ E) (h : S.count ρ E = E.deg)
    {Q : Place ℚ K} (hQ : Q ∈ E.support) :
    (S.atPoint Q).card = Q.deg ∧ S.restrict ρ Q = S.atPoint Q := by
  have hc := (S.count_eq_iff hE).mp h Q hQ
  have he := Finset.eq_of_subset_of_card_le (S.restrict_le ρ Q) ((S.size Q).trans hc.ge)
  exact ⟨he ▸ hc,he⟩

theorem full_support {o : Place ℚ K} {S : Fibres o ℓ} {E : Curve.Divisor ℚ K}
    {ρ : ℝ} (hE : 0 ≤ E) (h : S.count ρ E = E.deg) :
    S.localize ρ E = S.localize 1 E ∧ S.count 1 E = E.deg := by
  have he : S.localize ρ E = S.localize 1 E := by
    simp only [Fibres.localize,Finsupp.linearCombination_apply,Finsupp.sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Fibres.fibreCycle,Fibres.fibreCycle,(full_of_nonzero hE h hP).2,S.restrict_one]
  exact ⟨he,by rw [←S.degree_localize,←he,S.degree_localize,h]⟩

end CuspZeros

end
end DiskComplete
