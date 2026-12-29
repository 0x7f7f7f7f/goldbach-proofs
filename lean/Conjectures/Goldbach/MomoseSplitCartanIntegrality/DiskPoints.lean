import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateExpansion
import Conjectures.Erdos.MerelAllDimensions.M032
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalParameters

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.DiskPoints in the Goldbach archive (Apache-2.0).

section DiskPoint

/-!
Closed points of the complement of the two cusps. The discrete valuation
associated with a nonzero prime of R is provided by M014. Strong approximation
in M030 already gives every residue class using functions regular off o.

References: Conjectures.Erdos.MerelAllDimensions.M014 and M030,
CGandGameEngineLearner/goldbach-proofs at c5da554a9fe50e81035c99b22e0c75c63a87eb54.
-/

open CuspField Curve IsDedekindDomain WithZero IntermediateField
open scoped Classical
noncomputable section
namespace DiskPoint

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]
  (D : Model p K) (r : Relation p D.x D.y)

abbrev xR : D.R := ⟨D.x, subset_integralOver (Set.mem_singleton D.x)⟩

abbrev yR : D.R := ⟨D.y, D.y_integral r⟩

def affineMap : D.o.affineRing →ₐ[ℚ] D.R :=
  Subalgebra.inclusion fun _ hf => ((D.affine_iff_integral r).mp hf).1

/-- A closed point in the finite x-chart. -/
structure Closed where
  pt : Place ℚ K
  regular : pt.1 D.x ≤ 1

namespace Closed

variable {D} (P : Closed D)

abbrev F := P.pt.ResidueField

theorem off_cusps (r : Relation p D.x D.y) : P.pt ≠ D.o ∧ P.pt ≠ D.o' :=
  (D.x_regular_iff r P.pt).mp P.regular

def ringMapR : D.R →ₐ[ℚ] P.pt.ring where
  toFun f := ⟨f.val, P.pt.integralOver_subset (R := ℚ) P.regular f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def evalR : D.R →ₐ[ℚ] P.F :=
  (IsScalarTower.toAlgHom ℚ P.pt.ring P.F).comp P.ringMapR

def evalA (r : Relation p D.x D.y) : D.o.affineRing →ₐ[ℚ] P.F :=
  P.evalR.comp (affineMap D r)

abbrev first := P.evalR (xR D)

abbrev second (r : Relation p D.x D.y) := P.evalR (yR D r)

theorem evalR_zero_iff (f : D.R) : P.evalR f = 0 ↔ P.pt.1 (f : K) < 1 :=
  P.pt.residue_eq_zero_iff (P.ringMapR f)

theorem evalA_zero_iff (r : Relation p D.x D.y) (f : D.o.affineRing) :
    P.evalA r f = 0 ↔ P.pt.1 (f : K) < 1 :=
  P.evalR_zero_iff (affineMap D r f)

theorem numberField (r : Relation p D.x D.y) : NumberField P.F := by
  have := D.functionField r
  exact NumberField.of_module_finite ℚ P.F

/-- Every residue class has a representative with no pole outside the first cusp. -/
theorem evalA_surjective (r : Relation p D.x D.y) : Function.Surjective (P.evalA r) := by
  have := D.functionField r
  intro b
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective b
  let α : repartitions ℚ K := u.val • Repartition.oneOn {P.pt}
  obtain ⟨f, hf⟩ := strong_approximation α (Finsupp.single P.pt (-1)) D.o
  change ∀ Q ≠ D.o, Q.1 (f - u.val * (Repartition.oneOn {P.pt}).val Q) ≤
    exp (Finsupp.single P.pt (-1 : ℤ) Q) at hf
  have hnear : P.pt.1 (f - u.val) < 1 := by
    have h := hf P.pt (P.off_cusps r).1
    rw [Repartition.oneOn_apply, ite_eq_left (Set.mem_singleton P.pt), mul_one,
      Finsupp.single_eq_same] at h
    exact h.trans_lt (exp_lt_one_iff.mpr neg_one_lt_zero)
  have ha : f ∈ D.o.affineRing := by
    intro Q hQ
    by_cases he : Q = P.pt
    · subst Q
      simpa only [sub_add_cancel] using
        P.pt.1.map_add_le hnear.le (P.pt.mem_ring_iff.mp u.property)
    simpa only [Repartition.oneOn_apply, Set.mem_singleton_iff, ite_eq_right he, mul_zero, sub_zero,
      Finsupp.single_eq_of_ne he, exp_zero] using hf Q hQ
  refine ⟨⟨f, ha⟩, ?_⟩
  let v := P.ringMapR (affineMap D r ⟨f, ha⟩)
  change IsLocalRing.residue P.pt.ring v = IsLocalRing.residue P.pt.ring u
  rw [← sub_eq_zero, ← map_sub, P.pt.residue_eq_zero_iff]
  exact hnear

theorem evalR_surjective (r : Relation p D.x D.y) : Function.Surjective P.evalR := by
  intro b
  obtain ⟨f, hf⟩ := P.evalA_surjective r b
  exact ⟨affineMap D r f, hf⟩

theorem exists_zero (r : Relation p D.x D.y) :
    ∃ f : D.o.affineRing, f ≠ 0 ∧ P.evalA r f = 0 ∧ P.pt.ord f = 1 := by
  have := D.functionField r
  obtain ⟨f, hf, ho⟩ := Place.exists_mem_affineRing_ord_eq_one (P.off_cusps r).1
  refine ⟨⟨f, hf⟩, ?_, (P.evalA_zero_iff r _).mpr ?_, ho⟩
  · intro e
    have he : f = 0 := congrArg Subtype.val e
    simp [he] at ho
  · exact P.pt.valuation_lt_one_of_ord_pos (show 0 < P.pt.ord f by rw [ho]; decide)

theorem card_embeddings (r : Relation p D.x D.y) (Ω : Type*) [Field Ω]
    [Algebra ℚ Ω] [IsAlgClosed Ω] :
    Nat.card (P.F →ₐ[ℚ] Ω) = P.pt.deg := by
  have := D.functionField r
  change _ = Module.finrank ℚ P.F
  rw [Nat.card_eq_fintype_card, AlgHom.card]

end Closed

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω]

include r in
/-- The kernel determines the place. Lifting along residue evaluation
then gives the embedding of its residue field. -/
theorem exists_closed (e : D.R →ₐ[ℚ] Ω) (hne : RingHom.ker e.toRingHom ≠ ⊥) :
    ∃ (P : Closed D) (ι : P.F →ₐ[ℚ] Ω), ∀ f, ι (P.evalR f) = e f := by
  have : CharZero ℚ⟮D.x⟯ := Algebra.charZero_of_charZero ℚ _
  have := r.finite D.gen
  let v : HeightOneSpectrum D.R :=
    ⟨RingHom.ker e.toRingHom, RingHom.ker_isPrime _, hne⟩
  let P : Closed D := ⟨Place.ofPrime v, v.valuation_le_one (K := K) (xR D)⟩
  have hker : RingHom.ker P.evalR.toRingHom ≤ RingHom.ker e.toRingHom := by
    intro f hf
    have h : P.evalR f = 0 := RingHom.mem_ker.mp hf
    exact (v.valuation_lt_one_iff_mem (K := K) f).mp ((P.evalR_zero_iff f).mp h)
  refine ⟨P, AlgHom.liftOfSurjective P.evalR (P.evalR_surjective r) e hker, ?_⟩
  intro f
  exact AlgHom.liftOfSurjective_apply _ _ _ _ f

theorem exists_closed_affine (e : D.R →ₐ[ℚ] Ω) {f : D.o.affineRing}
    (hf : f ≠ 0) (hz : e (affineMap D r f) = 0) :
    ∃ (P : Closed D) (ι : P.F →ₐ[ℚ] Ω), ∀ g, ι (P.evalR g) = e g := by
  apply exists_closed D r e
  intro h
  have he : affineMap D r f = 0 := (RingHom.ker_eq_bot_iff_eq_zero _).mp h _ hz
  have hval := congrArg (fun u : D.R => u.val) he
  exact hf (Subtype.ext hval)

/-- The image of each ring is the entire embedded residue field. -/
theorem closed_images (e : D.R →ₐ[ℚ] Ω) (P : Closed D) (ι : P.F →ₐ[ℚ] Ω)
    (he : ∀ f, ι (P.evalR f) = e f) :
    (e.comp (affineMap D r)).range = ι.range ∧ e.range = ι.range := by
  constructor
  · ext z
    change (∃ f, e (affineMap D r f) = z) ↔ ∃ b, ι b = z
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨_, he _⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨f, rfl⟩ := P.evalA_surjective r b
      exact ⟨f, (he _).symm⟩
  · ext z
    change (∃ f, e f = z) ↔ ∃ b, ι b = z
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨_, he _⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨f, rfl⟩ := P.evalR_surjective r b
      exact ⟨f, (he f).symm⟩

theorem algebraic_of_zero (e : D.R →ₐ[ℚ] Ω) {f : D.o.affineRing}
    (hf : f ≠ 0) (hz : e (affineMap D r f) = 0) (g : D.R) :
    IsAlgebraic ℚ (e g) := by
  obtain ⟨P, ι, he⟩ := exists_closed_affine D r e hf hz
  have := D.functionField r
  rw [← he]
  exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (P.evalR g)).map ι).isAlgebraic

end DiskPoint
end

end DiskPoint

section DiskPointRational

/-!
At a simple root of the specialized modular polynomial the two coordinates
determine the whole normalization, since the derivative in Y clears all
denominators. A rational pair on the punctured Tate disk therefore gives
a degree-one place where the derivative in Y is a unit.
-/

open CuspField Curve Polynomial
open scoped Classical
noncomputable section
namespace DiskPoint

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ}
  {Ω : Type*} [Field Ω] [Algebra ℚ Ω]

section Algebraic

variable [NeZero p] (D : Model p K) (r : Relation p D.x D.y)

def deltaR : D.R := (r.poly.derivative.map (intEval (xR D))).eval (yR D r)

theorem deltaR_val : (deltaR D r : K) = D.delta r :=
  map_value D.R.val.toRingHom r.poly.derivative (xR D) (yR D r)

theorem deltaR_mul_mem (f : D.R) :
    deltaR D r * f ∈ Algebra.adjoin ℚ ({xR D, yR D r} : Set D.R) := by
  have h : D.R.val (deltaR D r * f) ∈
      (Algebra.adjoin ℚ ({xR D, yR D r} : Set D.R)).map D.R.val := by
    rw [AlgHom.map_adjoin, Set.image_pair, map_mul]
    change (deltaR D r : K) * f.val ∈ Algebra.adjoin ℚ ({D.x, D.y} : Set K)
    rw [deltaR_val]
    exact D.delta_mul_mem r f.property
  obtain ⟨g, hg, he⟩ := Subalgebra.mem_map.mp h
  rwa [← show g = deltaR D r * f from Subtype.ext he]

theorem deltaR_mem :
    deltaR D r ∈ Algebra.adjoin ℚ ({xR D, yR D r} : Set D.R) := by
  simpa only [mul_one] using deltaR_mul_mem D r 1

theorem eval_relation (e : D.R →ₐ[ℚ] Ω) :
    (r.poly.map (intEval (e (xR D)))).eval (e (yR D r)) = 0 := by
  have h : (r.poly.map (intEval (xR D))).eval (yR D r) = 0 := by
    apply Subtype.ext
    exact (map_value D.R.val.toRingHom r.poly (xR D) (yR D r)).trans r.root
  exact (map_value e.toRingHom r.poly (xR D) (yR D r)).symm.trans
    ((congrArg e h).trans (map_zero e))

theorem deltaR_ne_zero (e : D.R →ₐ[ℚ] Ω)
    (hs : (r.poly.map (intEval (e (xR D)))).Separable) : e (deltaR D r) ≠ 0 := by
  have h : e (deltaR D r) =
      (r.poly.map (intEval (e (xR D)))).derivative.eval (e (yR D r)) := by
    rw [derivative_map]
    exact map_value e.toRingHom r.poly.derivative (xR D) (yR D r)
  rw [h]
  exact hs.eval₂_derivative_ne_zero (RingHom.id Ω) (x := e (yR D r)) (eval_relation D r e)

theorem eval_ext (e g : D.R →ₐ[ℚ] Ω) (hn : e (deltaR D r) ≠ 0)
    (hx : e (xR D) = g (xR D)) (hy : e (yR D r) = g (yR D r)) : e = g := by
  have h : Algebra.adjoin ℚ ({xR D, yR D r} : Set D.R) ≤ AlgHom.equalizer e g := by
    apply Algebra.adjoin_le
    intro a ha
    rcases Set.mem_insert_iff.mp ha with h | h
    · rw [h]
      exact hx
    · rw [Set.mem_singleton_iff.mp h]
      exact hy
  have hd : e (deltaR D r) = g (deltaR D r) :=
    h (deltaR_mem D r)
  apply AlgHom.ext
  intro f
  have he : e (deltaR D r * f) = g (deltaR D r * f) := h (deltaR_mul_mem D r f)
  rw [map_mul, map_mul, ← hd] at he
  exact mul_left_cancel₀ hn he

theorem eval_mem (e : D.R →ₐ[ℚ] Ω) (hn : e (deltaR D r) ≠ 0)
    (E : IntermediateField ℚ Ω) (hx : e (xR D) ∈ E) (hy : e (yR D r) ∈ E) (f : D.R) :
    e f ∈ E := by
  have h : Algebra.adjoin ℚ ({xR D, yR D r} : Set D.R) ≤ E.toSubalgebra.comap e := by
    apply Algebra.adjoin_le
    intro a ha
    rcases Set.mem_insert_iff.mp ha with h | h
    · rw [h]
      exact hx
    · rw [Set.mem_singleton_iff.mp h]
      exact hy
  have hd : e (deltaR D r) ∈ E := h (deltaR_mem D r)
  have hf : e (deltaR D r * f) ∈ E := h (deltaR_mul_mem D r f)
  rw [map_mul] at hf
  simpa only [mul_div_cancel_left₀ _ hn] using E.div_mem hf hd

theorem eval_rat (e : D.R →ₐ[ℚ] Ω) (hn : e (deltaR D r) ≠ 0) {a b : ℚ}
    (hx : e (xR D) = algebraMap ℚ Ω a) (hy : e (yR D r) = algebraMap ℚ Ω b) (f : D.R) :
    ∃ c : ℚ, e f = algebraMap ℚ Ω c := by
  have h := eval_mem D r e hn ⊥ (IntermediateField.mem_bot.mpr ⟨a, hx.symm⟩)
    (IntermediateField.mem_bot.mpr ⟨b, hy.symm⟩) f
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h
  exact ⟨c, hc.symm⟩

theorem Closed.delta_unit (P : Closed D) (ι : P.F →ₐ[ℚ] Ω)
    (hn : ι (P.evalR (deltaR D r)) ≠ 0) : P.pt.1 (D.delta r) = 1 := by
  rw [← deltaR_val]
  refine (P.pt.mem_ring_iff.mp (P.ringMapR (deltaR D r)).property).eq_of_not_lt ?_
  intro h
  exact hn ((congrArg ι ((P.evalR_zero_iff _).mpr h)).trans (map_zero ι))

theorem rational_place (e : D.R →ₐ[ℚ] Ω) (hn : e (deltaR D r) ≠ 0) {a b : ℚ}
    (hx : e (xR D) = algebraMap ℚ Ω a) (hy : e (yR D r) = algebraMap ℚ Ω b) :
    ∃ P : Closed D, P.pt.deg = 1 ∧ P.pt ∈ fibre ℚ D.x a ∧ P.pt ∈ fibre ℚ D.y b ∧
      P.pt.1 (D.delta r) = 1 ∧
      ∀ f : D.R, e f = algebraMap ℚ Ω (P.pt.value f) := by
  have hker : RingHom.ker e.toRingHom ≠ ⊥ := by
    intro h
    have hi := (RingHom.injective_iff_ker_eq_bot e.toRingHom).mpr h
    have he : xR D = algebraMap ℚ D.R a := hi (hx.trans (e.commutes a).symm)
    have hc : D.x = algebraMap ℚ K a := congrArg Subtype.val he
    apply D.x_transcendental
    rw [hc]
    exact isAlgebraic_algebraMap a
  obtain ⟨P, ι, he⟩ := exists_closed D r e hker
  have hfibre (f : D.R) (c : ℚ) (hc : e f = algebraMap ℚ Ω c) :
      P.pt ∈ fibre ℚ f.val c := by
    apply (P.pt.algebraMap_eq_residue_iff c (P.ringMapR f)).mp
    exact ι.injective ((ι.commutes c).trans (hc.symm.trans (he f).symm))
  have hdeg : P.pt.deg = 1 := by
    rw [Place.deg, Algebra.finrank_eq_one_iff_bijective_algebraMap]
    refine ⟨(algebraMap ℚ P.F).injective, ?_⟩
    intro u
    obtain ⟨f, rfl⟩ := P.evalR_surjective r u
    obtain ⟨c, hc⟩ := eval_rat D r e hn hx hy f
    exact ⟨c, ι.injective ((ι.commutes c).trans (hc.symm.trans (he f).symm))⟩
  have hδ := Closed.delta_unit D r P ι ((he (deltaR D r)).trans_ne hn)
  have ha : P.pt ∈ fibre ℚ D.x a := hfibre _ _ hx
  refine ⟨P, hdeg, ha, hfibre _ _ hy, hδ, ?_⟩
  intro f
  obtain ⟨c, hc⟩ := eval_rat D r e hn hx hy f
  rw [fibre.value_eq (hfibre f c hc)]
  exact hc

end Algebraic

section Tate

variable [Fact p.Prime] (D : Model p K) (r : Relation p D.x D.y)
  {ℓ : ℕ} [Fact ℓ.Prime] {z : ℂ_[ℓ]}

/-- The x-coordinate alone detects simplicity at every point of this fibre. -/
theorem deltaR_ne_zero_tate (hΦ : r.poly = PhiPrime.Φ p) (e : D.R →ₐ[ℚ] ℂ_[ℓ])
    (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hx : e (xR D) = TateUnit.j z) :
    e (deltaR D r) ≠ 0 := by
  apply deltaR_ne_zero D r e
  rw [hΦ, hx]
  exact PhiDisk.separable ℓ p hz₀ hz

theorem rational_disk (hΦ : r.poly = PhiPrime.Φ p) (e : D.R →ₐ[ℚ] ℂ_[ℓ])
    (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hx : e (xR D) = TateUnit.j z)
    (hy : e (yR D r) = TateUnit.j (z ^ p)) {a b : ℚ}
    (ha : TateUnit.j z = algebraMap ℚ ℂ_[ℓ] a)
    (hb : TateUnit.j (z ^ p) = algebraMap ℚ ℂ_[ℓ] b) :
    ∃ P : Closed D, P.pt.deg = 1 ∧ P.pt ∈ fibre ℚ D.x a ∧ P.pt ∈ fibre ℚ D.y b ∧
      P.pt.1 (D.delta r) = 1 ∧
      ∀ f : D.R, e f = algebraMap ℚ ℂ_[ℓ] (P.pt.value f) :=
  rational_place D r e (deltaR_ne_zero_tate D r hΦ e hz₀ hz hx) (hx.trans ha) (hy.trans hb)

end Tate
end DiskPoint
end

end DiskPointRational

section DiskPointConjugates

/-!
Geometric points above an affine closed point. Equality of the affine
kernels gives equality of the places. M010 supplies the extension of a
conjugacy to an automorphism of the algebraically closed target.
-/

open CuspField Curve WithZero
open scoped Classical
noncomputable section
namespace DiskPoint

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]
  {D : Model p K}

/-- The second point may be the other cusp. -/
theorem affine_separates [IsFunctionField ℚ K] {o P Q : Place ℚ K}
    (hp : P ≠ o) (hq : Q ≠ o) (hne : P ≠ Q) :
    ∃ f : o.affineRing, P.1 (f : K) < 1 ∧ Q.1 (f : K) = 1 := by
  let n : Place ℚ K → ℤ := fun S => if S = P then 1 else 0
  have hn : 0 ≤ n := by
    intro S
    change (0 : ℤ) ≤ if S = P then 1 else 0
    split <;> decide
  have hs : ({P, Q} : Set (Place ℚ K)).Finite := (Set.finite_singleton Q).insert P
  obtain ⟨f, hf, hv⟩ := exists_valuation_eq hs (show o ∉ ({P, Q} : Set (Place ℚ K)) by
    simp [hp.symm, hq.symm]) n
  refine ⟨⟨f, hf hn⟩, ?_, ?_⟩
  · change P.1 f < 1
    rw [hv P (by simp), exp_lt_one_iff]
    simp [n]
  · change Q.1 f = 1
    rw [hv Q (by simp)]
    simp [n, hne.symm]

namespace Closed

variable (P : Closed D) (r : Relation p D.x D.y)

theorem point_eq_of_vanishing {Q : Place ℚ K} (hq : Q ≠ D.o)
    (h : ∀ f : D.o.affineRing, P.evalA r f = 0 → Q.1 (f : K) < 1) : P.pt = Q := by
  have := D.functionField r
  by_contra hn
  obtain ⟨f, hf, hqf⟩ := affine_separates (P.off_cusps r).1 hq hn
  exact (h f ((P.evalA_zero_iff r f).mpr hf)).ne hqf

theorem eq_of_vanishing (Q : Closed D)
    (h : ∀ f, P.evalA r f = 0 → Q.evalA r f = 0) : P = Q := by
  have he := P.point_eq_of_vanishing r (Q.off_cusps r).1
    (fun f hf => (Q.evalA_zero_iff r f).mp (h f hf))
  cases P
  cases Q
  dsimp only at he
  cases he
  rfl

variable (Ω : Type*) [Field Ω] [Algebra ℚ Ω]

/-- A geometric point over P, in terms of affine functions only. -/
abbrev Geometric :=
  {e : D.o.affineRing →ₐ[ℚ] Ω // ∀ f : D.o.affineRing, e f = 0 ↔ P.pt.1 (f : K) < 1}

def geometric (ι : P.F →ₐ[ℚ] Ω) : P.Geometric Ω :=
  ⟨ι.comp (P.evalA r), fun f =>
    (map_eq_zero_iff ι ι.injective).trans (P.evalA_zero_iff r f)⟩

theorem geometric_apply (ι : P.F →ₐ[ℚ] Ω) (f : D.o.affineRing) :
    (P.geometric r Ω ι).val f = ι (P.evalA r f) := rfl

theorem geometric_bijective : Function.Bijective (P.geometric r Ω) := by
  constructor
  · intro ι τ he
    apply AlgHom.ext
    intro b
    obtain ⟨f, rfl⟩ := P.evalA_surjective r b
    exact congrArg (fun e : P.Geometric Ω => e.val f) he
  · intro e
    have hk : RingHom.ker (P.evalA r).toRingHom ≤ RingHom.ker e.val.toRingHom := by
      intro f hf
      have hz : P.evalA r f = 0 := RingHom.mem_ker.mp hf
      exact RingHom.mem_ker.mpr ((e.property f).mpr ((P.evalA_zero_iff r f).mp hz))
    refine ⟨AlgHom.liftOfSurjective (P.evalA r) (P.evalA_surjective r) e.val hk, ?_⟩
    apply Subtype.ext
    exact AlgHom.liftOfSurjective_comp _ _ _ hk

def geometricEquiv : (P.F →ₐ[ℚ] Ω) ≃ P.Geometric Ω :=
  Equiv.ofBijective (P.geometric r Ω) (P.geometric_bijective r Ω)

include r in
theorem card_geometric [IsAlgClosed Ω] : Nat.card (P.Geometric Ω) = P.pt.deg :=
  (Nat.card_congr (P.geometricEquiv r Ω).symm).trans (P.card_embeddings r Ω)

variable {Ω}

include r in
theorem embeddings_conjugate [IsAlgClosed Ω] (ι τ : P.F →ₐ[ℚ] Ω) :
    ∃ σ : Ω ≃ₐ[ℚ] Ω, ∀ b, σ (ι b) = τ b := by
  have := D.functionField r
  exact IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq
    (ι := ι) (ι' := τ) (trdeg_eq_zero.trans_lt Cardinal.aleph0_pos)
    (((RingHom.injective_iff_ker_eq_bot ι).mp ι.injective).trans
      ((RingHom.injective_iff_ker_eq_bot τ).mp τ.injective).symm)

include r in
theorem geometric_conjugate [IsAlgClosed Ω] (e g : P.Geometric Ω) :
    ∃ σ : Ω ≃ₐ[ℚ] Ω, ∀ f, σ (e.val f) = g.val f := by
  obtain ⟨ι, rfl⟩ := (P.geometric_bijective r Ω).2 e
  obtain ⟨τ, rfl⟩ := (P.geometric_bijective r Ω).2 g
  obtain ⟨σ, hσ⟩ := P.embeddings_conjugate r ι τ
  exact ⟨σ, fun f => hσ (P.evalA r f)⟩

end Closed

variable (D : Model p K) (r : Relation p D.x D.y)
  {Ω : Type*} [Field Ω] [Algebra ℚ Ω]

/-- The affine kernel both detects and uniquely determines the place in the finite chart. -/
theorem existsUnique_closed (e : D.R →ₐ[ℚ] Ω) {f : D.o.affineRing}
    (hf : f ≠ 0) (hz : e (affineMap D r f) = 0) :
    ∃! P : Closed D, ∀ g : D.o.affineRing, e (affineMap D r g) = 0 ↔ P.pt.1 (g : K) < 1 := by
  obtain ⟨P, ι, he⟩ := exists_closed_affine D r e hf hz
  have h (g : D.o.affineRing) : e (affineMap D r g) = 0 ↔ P.pt.1 (g : K) < 1 := by
    rw [← he, map_eq_zero_iff ι ι.injective]
    exact P.evalA_zero_iff r g
  refine ⟨P, h, ?_⟩
  intro Q hQ
  exact Q.eq_of_vanishing r P fun g hg =>
    (P.evalA_zero_iff r g).mpr ((h g).mp ((hQ g).mpr ((Q.evalA_zero_iff r g).mp hg)))

end DiskPoint
end

end DiskPointConjugates

section DiskPointFamily

/-!
Parametrizing a complete geometric fibre above a closed point. We keep the
source Tate parameter as an explicit function of the embedding so that the
Coleman product can be indexed by the same parameters.
-/

open CuspField Curve MazurQuotient MazurTate TateCurvesTheta
open scoped Classical
noncomputable section
namespace DiskPoint

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/-- The directed edge from the j-invariant at z to the one at z^p. -/
abbrev OnDisk (p : ℕ) (x y : ℂ_[ℓ]) : Prop :=
  ∃ z : ℂ_[ℓ], z ≠ 0 ∧ ‖z‖ < 1 ∧ TateUnit.j z = x ∧ TateUnit.j (z ^ p) = y

omit [Fact p.Prime] in
theorem OnDisk.unique {x y : ℂ_[ℓ]} (h : OnDisk p x y)
    {z : ℂ_[ℓ]} (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hx : TateUnit.j z = x) :
    h.choose = z := by
  have hx' : 1 < ‖x‖ := by
    rw [← hx, TateUnit.norm_j (norm_pos_iff.mpr hz₀) hz]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hz₀)).mpr hz
  obtain ⟨ha, hb, hc, _⟩ := h.choose_spec
  exact (disk_param hx').unique ⟨ha, hb, hc⟩ ⟨hz₀, hz, hx⟩

/-- Index type used by DiskFamily, using the number field algebra structure. -/
abbrev NumberEmbeddings (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] :=
  E →ₐ[ℚ] ℂ_[p]

private def numberEquiv (E : Type) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] :
    (E →+* ℂ_[ℓ]) ≃ NumberEmbeddings E ℓ := RingHom.equivRatAlgHom E ℂ_[ℓ]

namespace Closed

variable {K : Type} [Field K] [Algebra ℚ K] {D : Model p K}
  (P : Closed D) (r : Relation p D.x D.y)

/-- All embeddings are taken over the constant field of the curve. -/
def AllOnDisk (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ ι : P.F →ₐ[ℚ] ℂ_[ℓ], OnDisk p (ι P.first) (ι (P.second r))

def parameter (h : P.AllOnDisk r ℓ) (ι : P.F →ₐ[ℚ] ℂ_[ℓ]) : ℂ_[ℓ] :=
  (h ι).choose

theorem parameter_spec (h : P.AllOnDisk r ℓ) (ι : P.F →ₐ[ℚ] ℂ_[ℓ]) :
    P.parameter r h ι ≠ 0 ∧ ‖P.parameter r h ι‖ < 1 ∧
      TateUnit.j (P.parameter r h ι) = ι P.first ∧
      TateUnit.j (P.parameter r h ι ^ p) = ι (P.second r) :=
  (h ι).choose_spec

theorem parameter_eq (h : P.AllOnDisk r ℓ) (ι : P.F →ₐ[ℚ] ℂ_[ℓ])
    {z : ℂ_[ℓ]} (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hx : TateUnit.j z = ι P.first) :
    P.parameter r h ι = z :=
  OnDisk.unique (h ι) hz₀ hz hx

/-- A lift of every residue homomorphism to a disk evaluation suffices. -/
theorem allOnDisk_of_eval
    (h : ∀ ι : P.F →ₐ[ℚ] ℂ_[ℓ], ∃ (z : ℂ_[ℓ]) (e : D.R →ₐ[ℚ] ℂ_[ℓ]),
      z ≠ 0 ∧ ‖z‖ < 1 ∧ e (xR D) = TateUnit.j z ∧ e (yR D r) = TateUnit.j (z ^ p) ∧
        ∀ f, e f = ι (P.evalR f)) :
    P.AllOnDisk r ℓ := by
  intro ι
  obtain ⟨z, e, hz₀, hz, hx, hy, he⟩ := h ι
  exact ⟨z, hz₀, hz, hx.symm.trans (he _), hy.symm.trans (he _)⟩

abbrev Embeddings (ℓ : ℕ) [Fact ℓ.Prime] := P.F →ₐ[ℚ] ℂ_[ℓ]

/-- The field structure in DiskFamily is the number field one, whereas
the residue map uses the algebra coming from the valuation ring. -/
private def residueEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    (P.F →+* ℂ_[ℓ]) ≃ P.Embeddings ℓ := RingHom.equivRatAlgHom P.F ℂ_[ℓ]

def toEmbedding (σ : P.F →+* ℂ_[ℓ]) : P.Embeddings ℓ := P.residueEquiv ℓ σ

section Family

variable [NumberField P.F]

def embeddingsEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    NumberEmbeddings P.F ℓ ≃ P.Embeddings ℓ :=
  (numberEquiv P.F ℓ).symm.trans (P.residueEquiv ℓ)

def family (hp : 2 < p) (h : P.AllOnDisk r p) : DiskFamily P.F p where
  large := hp
  first := P.first
  second := P.second r
  s σ :=
    let ι := P.embeddingsEquiv p σ
    TateParameter.ofNormLtOne (P.parameter_spec r h ι).1 (P.parameter_spec r h ι).2.1
  t σ :=
    let ι := P.embeddingsEquiv p σ
    TateParameter.ofNormLtOne (pow_ne_zero p (P.parameter_spec r h ι).1)
      (by rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) (P.parameter_spec r h ι).2.1 (NeZero.ne p))
  left σ := by
    rw [← specialize_j]
    exact (P.parameter_spec r h (P.embeddingsEquiv p σ)).2.2.1
  right σ := by
    rw [← specialize_j]
    exact (P.parameter_spec r h (P.embeddingsEquiv p σ)).2.2.2
  period σ := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, TateParameter.ofNormLtOne_q]

theorem family_source (hp : 2 < p) (h : P.AllOnDisk r p) (σ : NumberEmbeddings P.F p) :
    ((P.family r hp h).s σ).q.val = P.parameter r h (P.embeddingsEquiv p σ) := rfl

theorem family_first (hp : 2 < p) (h : P.AllOnDisk r p) :
    (P.family r hp h).first = P.first := rfl

theorem family_second (hp : 2 < p) (h : P.AllOnDisk r p) :
    (P.family r hp h).second = P.second r := rfl

end Family

end Closed
end DiskPoint
end

end DiskPointFamily
