import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TorsionLines
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateTraces
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalReciprocity
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ComplexPeriods

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.GaloisCharacters in the Goldbach archive (Apache-2.0).

section LineBasis

/-!
Basis data for a cyclic submodule of the m-torsion and the quotient.
The projection onto the quotient will also read the second character
in a different local uniformization.
-/

open scoped Classical
noncomputable section
namespace MazurTate

variable {G H U : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup U]
    {m : ℕ} {R T : G}

abbrev project (R : G) := QuotientAddGroup.mk' (AddSubgroup.zmultiples R)

theorem project_zero_iff {R X : G} :
    project R X = 0 ↔ X ∈ AddSubgroup.zmultiples R :=
  QuotientAddGroup.eq_zero_iff _

theorem project_zero (R : G) : project R R = 0 :=
  project_zero_iff.mpr (AddSubgroup.mem_zmultiples _)

structure LineBasis (m : ℕ) (R T : G) : Prop where
  order : addOrderOf R = m
  killed : m • T = 0
  rank : addOrderOf (project R T) = m
  span : ∀ X : G, m • X = 0 → ∃ i j : ℤ, X = i • T + j • R

theorem LineBasis.project_mem (c : LineBasis m R T) {X : G} (hx : m • X = 0) :
    project R X ∈ AddSubgroup.zmultiples (project R T) := by
  obtain ⟨i,j,he⟩ := c.span _ hx
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨i,by
    rw [he,map_add,map_zsmul,map_zsmul,project_zero,smul_zero,add_zero]⟩

theorem LineBasis.project_eq (c : LineBasis m R T) {i j : ℕ} :
    i • project R T = j • project R T ↔ (i : ZMod m) = j := by
  rw [nsmul_eq_nsmul_iff_modEq,c.rank,ZMod.natCast_eq_natCast_iff]

theorem LineBasis.restrict {f : G →+ H} (hi : Function.Injective f)
    (h : LineBasis m (f R) (f T)) : LineBasis m R T := by
  have hT : m • T = 0 := hi (by rw [map_nsmul,h.killed,map_zero])
  refine ⟨(addOrderOf_injective f hi R).symm.trans h.order,hT,?_,?_⟩
  · apply Nat.dvd_antisymm
    · exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [←map_nsmul,hT,map_zero])
    rw [←h.rank]
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [←map_nsmul,←map_nsmul,project_zero_iff]
    have hm := addOrderOf_nsmul_eq_zero (project R T)
    rw [←map_nsmul,project_zero_iff] at hm
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨i,by rw [←map_zsmul,hi]⟩
  · intro X hx
    obtain ⟨i,j,he⟩ := h.span (f X) (by rw [←map_nsmul,hx,map_zero])
    exact ⟨i,j,hi (by rw [map_add,map_zsmul,map_zsmul,he])⟩

theorem Cover.lineBasis {q u v : U} {π : U →+ H} (c : Cover q π)
    (ho : addOrderOf (π v) = m) (hu : m • u = q) (hv : m • v = 0)
    (gen : ∀ w : U, m • w = 0 → w ∈ AddSubgroup.zmultiples v) :
    LineBasis m (π v) (π u) := by
  refine ⟨ho,c.kills hu,?_,fun _ ha => c.span hu gen ha⟩
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [←map_nsmul,c.kills hu,map_zero])
  let n := addOrderOf (project (π v) (π u))
  have hz : project (π v) (n • π u) = 0 := by rw [map_nsmul];exact addOrderOf_nsmul_eq_zero _
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (project_zero_iff.mp hz)
  obtain ⟨k,hk⟩ := (c.ker (n • u-i • v)).mp (by rw [map_sub,map_nsmul,map_zsmul,hi,sub_self])
  apply Int.natCast_dvd_natCast.mp
  refine ⟨k,?_⟩
  apply c.period
  change (n : ℤ) • q = ((m : ℤ) * k) • q
  rw [mul_smul,natCast_zsmul,natCast_zsmul,hk,smul_sub,smul_comm m n,hu,smul_comm m i,hv,
    smul_zero,sub_zero]

end MazurTate

end
end LineBasis

section LineCharacter

/-! The two diagonal characters of the action on a marked line and
on the quotient by that line. No choice of complement enters their
defining equations. -/

open MazurLine MazurTate
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F}
    {m : ℕ} {R T : Points E}

theorem conjugate_one (P : Points E) : conjugate E 1 P = P := by cases P <;> rfl

theorem conjugate_mul (σ τ : L ≃ₐ[F] L) (P : Points E) :
    conjugate E (σ*τ) P = conjugate E σ (conjugate E τ P) := by cases P <;> rfl

private theorem cyclic_character {H : Type} [AddCommGroup H] (f : Points E →+ H)
    (hm : 0 < m) (ho : addOrderOf (f T) = m)
    (hs : ∀ σ : L ≃ₐ[F] L, f (conjugate E σ T) ∈ AddSubgroup.zmultiples (f T))
    (hc : ∀ (σ : L ≃ₐ[F] L) (X Y : Points E), f X = f Y →
      f (conjugate E σ X) = f (conjugate E σ Y)) :
    ∃ χ : (L ≃ₐ[F] L) →* (ZMod m)ˣ, ∀ σ, f (conjugate E σ T) = (χ σ).val.val • f T := by
  subst m
  have : NeZero (addOrderOf (f T)) := ⟨hm.ne'⟩
  have he (σ : L ≃ₐ[F] L) : ∃ k : ℕ, f (conjugate E σ T) = k • f T := by
    obtain ⟨i,hi⟩ := (finEquivZMultiples (addOrderOf_pos_iff.mp hm)).surjective ⟨_,hs σ⟩
    exact ⟨i.val,(congrArg Subtype.val hi).symm⟩
  choose k hk using he
  let χ : (L ≃ₐ[F] L) →* ZMod (addOrderOf (f T)) :=
    { toFun := fun σ => (k σ : ZMod (addOrderOf (f T)))
      map_one' := by
        rw [←Nat.cast_one,ZMod.natCast_eq_natCast_iff,←nsmul_eq_nsmul_iff_modEq,
          ←hk,conjugate_one,one_smul]
      map_mul' := by
        intro σ τ
        have ht : f (conjugate E τ T) = f (k τ • T) := by rw [map_nsmul,hk]
        rw [←Nat.cast_mul,ZMod.natCast_eq_natCast_iff,←nsmul_eq_nsmul_iff_modEq,
          ←hk,conjugate_mul,hc σ _ _ ht,map_nsmul,map_nsmul,hk,Nat.mul_comm,mul_smul] }
  refine ⟨χ.toHomUnits,fun σ => ?_⟩
  change f (conjugate E σ T) = (k σ : ZMod (addOrderOf (f T))).val • f T
  rw [ZMod.val_natCast,mod_addOrderOf_nsmul,hk]

structure Characters (m : ℕ) (R : Points E) where
  line : (L ≃ₐ[F] L) →* (ZMod m)ˣ
  quotient : (L ≃ₐ[F] L) →* (ZMod m)ˣ
  act : ∀ σ, conjugate E σ R = (line σ).val.val • R
  modLine : ∀ σ X, m • X = 0 →
    project R (conjugate E σ X) = (quotient σ).val.val • project R X

theorem characters_exist (hm : 0 < m) (h : LineBasis m R T)
    (hs : ∀ σ : L ≃ₐ[F] L, AddSubgroup.zmultiples (conjugate E σ R) =
      AddSubgroup.zmultiples R) : Nonempty (Characters m R) := by
  have hR (σ : L ≃ₐ[F] L) : conjugate E σ R ∈ AddSubgroup.zmultiples R := by
    rw [←hs]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨χ,hχ⟩ := cyclic_character (T := R) (AddMonoidHom.id _) hm h.order hR
    (fun σ _ _ he => congrArg (conjugate E σ) he)
  have zero (σ : L ≃ₐ[F] L) : project R (conjugate E σ R) = 0 := project_zero_iff.mpr (hR σ)
  have hc (σ : L ≃ₐ[F] L) (X Y : Points E) (he : project R X = project R Y) :
      project R (conjugate E σ X) = project R (conjugate E σ Y) := by
    have hxy : X-Y ∈ AddSubgroup.zmultiples R := project_zero_iff.mp (by rw [map_sub,he,sub_self])
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp hxy
    rw [←sub_eq_zero,←map_sub,←map_sub,←hi,map_zsmul,map_zsmul,zero,smul_zero]
  obtain ⟨ψ,hψ⟩ := cyclic_character (T := T) (project R) hm h.rank
    (fun σ => h.project_mem (by rw [←map_nsmul,h.killed,map_zero])) hc
  refine ⟨⟨χ,ψ,hχ,?_⟩⟩
  intro σ X hx
  obtain ⟨i,j,he⟩ := h.span X hx
  rw [he,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul,hψ,zero,
    smul_zero, add_zero,map_add,map_zsmul,map_zsmul,project_zero,smul_zero,add_zero,smul_comm i]

namespace Characters

def ratio (χ : Characters m R) : (L ≃ₐ[F] L) →* (ZMod m)ˣ :=
  χ.line / χ.quotient

theorem ratio_eq_one [NeZero m] (χ : Characters m R) (h : LineBasis m R T)
    (σ : L ≃ₐ[F] L) (hr : conjugate E σ R = R) (ht : conjugate E σ T = T) :
    χ.ratio σ = 1 := by
  have h₁ := (χ.act σ).symm.trans (hr.trans (one_smul ℕ R).symm)
  have h₂ := (χ.modLine σ T h.killed).symm.trans
    ((congrArg (project R) ht).trans (one_smul ℕ _).symm)
  rw [nsmul_eq_nsmul_iff_modEq,h.order,←ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val,Nat.cast_one] at h₁
  rw [h.project_eq,ZMod.natCast_zmod_val,Nat.cast_one] at h₂
  exact div_eq_one.mpr (Units.ext (h₁.trans h₂.symm))

end Characters
end MazurQuotient

end
end LineCharacter

section NonsplitAction

/-!
The action on a stable line and on its quotient, tested against an
endomorphism of the torsion alone. The nonsplit quadratic relation makes
the projection of U R a generator at the full prime power level.
-/

open MazurLine MazurTate
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F}
    {m p r a : ℕ} {R T : Points E} {d : ℤ}

abbrev MTorsion (E : WeierstrassCurve F) (m : ℕ) :=
  AddSubgroup.torsionBy (Points E) (m : ℤ)

/-- Conjugation restricted to the points killed by m. -/
def torsionAction (E : WeierstrassCurve F) (m : ℕ) (σ : L ≃ₐ[F] L) :
    MTorsion E m →+ MTorsion E m where
  toFun X := ⟨conjugate E σ X.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp X.property, map_zero])⟩
  map_zero' := Subtype.ext (map_zero (conjugate E σ))
  map_add' X Y := Subtype.ext (map_add (conjugate E σ) X.val Y.val)

theorem torsionAction_mul (σ τ : L ≃ₐ[F] L) (X : MTorsion E m) :
    torsionAction E m (σ * τ) X = torsionAction E m σ (torsionAction E m τ X) :=
  Subtype.ext (conjugate_mul σ τ X.val)

private theorem nonsplit_coprime (hp : p.Prime) (hm : m = p ^ (r + 1))
    (hns : ¬ IsSquare (-(d : ZMod p))) (i : ℤ) : IsCoprime (i * i + d) (m : ℤ) := by
  rw [hm, Nat.cast_pow]
  apply IsCoprime.pow_right
  apply IsCoprime.symm
  apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  rw [Int.cast_add, Int.cast_mul] at hz
  exact hns ⟨(i : ZMod p), (eq_neg_of_add_eq_zero_left hz).symm⟩

/-- Write U T = i T + j R. Projection of the quadratic relation on T gives
(i² + d) π(T) = -j π(U R), so a multiple of π(U R) is π(T). -/
theorem nonsplit_generator (c : LineBasis m R T) (hp : p.Prime) (hm : m = p ^ (r + 1))
    (U : MTorsion E m →+ MTorsion E m) (hns : ¬ IsSquare (-(d : ZMod p)))
    (hU : ∀ X, U (U X) + d • X = 0) (S : MTorsion E m) (hS : S.val = R) :
    ∃ k : ℤ, project R (k • (U S).val) = project R T := by
  let B : MTorsion E m := ⟨T, AddSubgroup.torsionBy.nsmul_iff.mpr c.killed⟩
  let π := (project R).comp (MTorsion E m).subtype
  have hπS : π S = 0 := by
    change project R S.val = 0
    rw [hS, project_zero]
  obtain ⟨i, j, hij⟩ := c.span (U B).val (AddSubgroup.torsionBy.nsmul_iff.mp (U B).property)
  have hB : U B = i • B + j • S := by
    apply Subtype.ext
    change (U B).val = i • T + j • S.val
    rw [hS, hij]
  have hπB : π (U B) = i • π B := by
    rw [hB, map_add, map_zsmul, map_zsmul, hπS, smul_zero, add_zero]
  have hUU : U (U B) = i • U B + j • U S :=
    (congrArg U hB).trans (by rw [map_add, map_zsmul, map_zsmul])
  have he := congrArg π (hU B)
  rw [map_add, hUU, map_add, map_zsmul, map_zsmul, map_zsmul, hπB, map_zero] at he
  have hrel : (i * i + d) • π B = (-j) • π (U S) := by
    rw [add_smul, mul_smul, neg_smul]
    apply eq_neg_of_add_eq_zero_left
    rw [add_right_comm]
    exact he
  have hz : (m : ℤ) • π B = 0 := by
    rw [natCast_zsmul, ← map_nsmul, AddSubgroup.torsionBy.nsmul, map_zero]
  obtain ⟨u, v, huv⟩ := nonsplit_coprime hp hm hns i
  refine ⟨u * (-j), ?_⟩
  rw [map_zsmul]
  change (u * (-j)) • π (U S) = π B
  calc
    (u * (-j)) • π (U S) = u • ((i * i + d) • π B) := by rw [mul_smul, hrel]
    _ = u • ((i * i + d) • π B) + v • ((m : ℤ) • π B) := by
      rw [hz, smul_zero, add_zero]
    _ = π B := by rw [← mul_smul, ← mul_smul, ← add_smul, huv, one_smul]

namespace Characters

/-- A commuting action has exactly the same character on the line and quotient. -/
theorem ratio_eq_one_of_commute (χ : Characters m R) (c : LineBasis m R T)
    (hp : p.Prime) (hm : m = p ^ (r + 1)) (τ : L ≃ₐ[F] L)
    (U : MTorsion E m →+ MTorsion E m) (hns : ¬ IsSquare (-(d : ZMod p)))
    (hU : ∀ X, U (U X) + d • X = 0)
    (hc : ∀ X, torsionAction E m τ (U X) = U (torsionAction E m τ X)) :
    χ.ratio τ = 1 := by
  haveI : NeZero m := ⟨by rw [hm]; exact pow_ne_zero _ hp.ne_zero⟩
  let S : MTorsion E m := ⟨R, AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← c.order, addOrderOf_nsmul_eq_zero])⟩
  obtain ⟨k, hk⟩ := nonsplit_generator c hp hm U hns hU S rfl
  have hS : torsionAction E m τ S = (χ.line τ).val.val • S := Subtype.ext (χ.act τ)
  let Y := k • U S
  have hY : torsionAction E m τ Y = (χ.line τ).val.val • Y := by
    dsimp only [Y]
    rw [map_zsmul, hc, hS, map_nsmul, smul_comm k]
  have hact : conjugate E τ Y.val = (χ.line τ).val.val • Y.val := congrArg Subtype.val hY
  have hproj : project R Y.val = project R T := hk
  have he := χ.modLine τ Y.val (AddSubgroup.torsionBy.nsmul_iff.mp Y.property)
  rw [hact, map_nsmul, hproj, c.project_eq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he
  exact div_eq_one.mpr (Units.ext he)

private theorem scalar_val [NeZero m] {G : Type} [AddCommGroup G] {X : G}
    (ho : addOrderOf X = m) {z : ZMod m} {n : ℤ} (h : z.val • X = n • X) :
    z = (n : ZMod m) := by
  have he : (z.val : ℤ) • X = n • X := by rw [natCast_zsmul, h]
  have hd := addOrderOf_dvd_sub_iff_zsmul_eq_zsmul.mpr he
  rw [ho] at hd
  have hz := (ZMod.intCast_eq_intCast_iff_dvd_sub n z.val m).mpr hd
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
  exact hz.symm

/-- A scalar action on the torsion suffices for every nonzero level. -/
theorem ratio_eq_one_of_scalar [NeZero m] (χ : Characters m R) (c : LineBasis m R T)
    (τ : L ≃ₐ[F] L) {n : ℤ}
    (hs : ∀ X : MTorsion E m, torsionAction E m τ X = n • X) : χ.ratio τ = 1 := by
  have h (X : Points E) (hx : m • X = 0) : conjugate E τ X = n • X :=
    congrArg Subtype.val (hs ⟨X, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩)
  have hR := (χ.act τ).symm.trans (h R (by rw [← c.order, addOrderOf_nsmul_eq_zero]))
  have hT := (χ.modLine τ T c.killed).symm
  rw [h T c.killed, map_zsmul] at hT
  exact div_eq_one.mpr (Units.ext ((scalar_val c.order hR).trans (scalar_val c.rank hT).symm))

/-- Remove an exponent prime to p from the argument of the character. -/
theorem ratio_pow_of_power (χ : Characters m R) (hp : p.Prime) (hm : m = p ^ (r + 1))
    (ha : a.Coprime p) (σ : L ≃ₐ[F] L) (h : χ.ratio (σ ^ a) ^ (p - 1) = 1) :
    χ.ratio σ ^ (p - 1) = 1 := by
  subst m
  have ht : (χ.ratio σ ^ (p - 1)) ^ a = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← map_pow]
    exact h
  have hu := ArtinProduct.pow_pred_primary hp r (χ.ratio σ)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ht) (orderOf_dvd_of_pow_eq_one hu)
  rw [(ha.pow_right r).gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

theorem ratio_pow_of_commute (χ : Characters m R) (c : LineBasis m R T)
    (hp : p.Prime) (hm : m = p ^ (r + 1)) (ha : a.Coprime p) (σ : L ≃ₐ[F] L)
    (U : MTorsion E m →+ MTorsion E m) (hns : ¬ IsSquare (-(d : ZMod p)))
    (hU : ∀ X, U (U X) + d • X = 0)
    (hc : ∀ X, torsionAction E m (σ ^ a) (U X) = U (torsionAction E m (σ ^ a) X)) :
    χ.ratio σ ^ (p - 1) = 1 := by
  apply χ.ratio_pow_of_power hp hm ha σ
  rw [χ.ratio_eq_one_of_commute c hp hm _ U hns hU hc, one_pow]

theorem ratio_pow_of_scalar (χ : Characters m R) (c : LineBasis m R T)
    (hp : p.Prime) (hm : m = p ^ (r + 1)) (ha : a.Coprime p) (σ : L ≃ₐ[F] L)
    {n : ℤ} (hs : ∀ X : MTorsion E m, torsionAction E m (σ ^ a) X = n • X) :
    χ.ratio σ ^ (p - 1) = 1 := by
  haveI : NeZero m := ⟨by rw [hm]; exact pow_ne_zero _ hp.ne_zero⟩
  apply χ.ratio_pow_of_power hp hm ha σ
  rw [χ.ratio_eq_one_of_scalar c _ hs, one_pow]

/-- In the anticommuting case the squared action commutes. -/
theorem ratio_pow_of_anticommute (χ : Characters m R) (c : LineBasis m R T)
    (hp : p.Prime) (hodd : 2 < p) (hm : m = p ^ (r + 1)) (ha : a.Coprime p)
    (σ : L ≃ₐ[F] L) (U : MTorsion E m →+ MTorsion E m)
    (hns : ¬ IsSquare (-(d : ZMod p))) (hU : ∀ X, U (U X) + d • X = 0)
    (hc : ∀ X, torsionAction E m (σ ^ a) (U X) = -U (torsionAction E m (σ ^ a) X)) :
    χ.ratio σ ^ (p - 1) = 1 := by
  have hsq (X : MTorsion E m) :
      torsionAction E m ((σ ^ a) ^ 2) (U X) = U (torsionAction E m ((σ ^ a) ^ 2) X) := by
    rw [sq, torsionAction_mul, torsionAction_mul, hc, map_neg, hc, neg_neg]
  apply χ.ratio_pow_of_power hp hm ha σ
  obtain ⟨k, hk⟩ := (hp.even_sub_one (by omega)).two_dvd
  rw [hk, pow_mul, ← map_pow, χ.ratio_eq_one_of_commute c hp hm _ U hns hU hsq, one_pow]

end Characters
end MazurQuotient
end

end NonsplitAction

section FrobIteration

/-!
Two uniform exponents. The first makes the action linear over an
auxiliary number field, and the second fixes an auxiliary torsion
group. Neither exponent depends on the varying prime-power level.
-/

open MazurLine
open scoped Classical
noncomputable section
namespace MazurQuotient

def fieldPower (F : Type) [Field F] [NumberField F] :=
  Nat.card (Equiv.Perm (F →ₐ[ℚ] L))

theorem fieldPower_pos (F : Type) [Field F] [NumberField F] : 0 < fieldPower F :=
  Nat.card_pos

variable {B : Type} [Field B] [Algebra B L] {F : Type} [Field F] [Algebra F L]

theorem lift_power (F : Type) [Field F] [NumberField F] [Algebra F L]
    (σ : L ≃ₐ[B] L) : ∃ τ : L ≃ₐ[F] L, ∀ x, τ x = (σ ^ fieldPower F) x := by
  let s := σ.toRingEquiv.toRatAlgEquiv
  let g : Equiv.Perm (F →ₐ[ℚ] L) :=
    { toFun := fun i => s.toAlgHom.comp i
      invFun := fun i => s.symm.toAlgHom.comp i
      left_inv := fun i => AlgHom.ext fun x => s.symm_apply_apply (i x)
      right_inv := fun i => AlgHom.ext fun x => s.apply_symm_apply (i x) }
  let i := (algebraMap F L).toRatAlgHom
  have he (n : ℕ) (x : F) : ((g^n) i) x = (σ^n) (algebraMap F L x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',AlgEquiv.mul_apply,←ih]
      rfl
  have hf (x : F) : (σ ^ fieldPower F) (algebraMap F L x) = algebraMap F L x := by
    rw [←he,fieldPower,pow_card_eq_one']
    rfl
  exact ⟨{ (σ ^ fieldPower F).toRingEquiv with commutes' := hf },fun _ => rfl⟩

def auxiliaryPower (A : WeierstrassCurve F) (d : ℕ) :=
  Nat.card (Equiv.Perm (MTorsion A d))

variable {A : WeierstrassCurve F} {d : ℕ}

theorem auxiliaryPower_pos (hd : 0 < d) (hc : Nat.card (MTorsion A d) = d^2) :
    0 < auxiliaryPower A d := by
  have : Finite (MTorsion A d) := Nat.finite_of_card_ne_zero (by rw [hc];exact (pow_pos hd 2).ne')
  exact Nat.card_pos

theorem auxiliary_fixed (τ : L ≃ₐ[F] L) (P : Points A) (hp : d • P = 0) :
    conjugate A (τ^auxiliaryPower A d) P = P := by
  let g : Equiv.Perm (MTorsion A d) :=
    { toFun := torsionAction A d τ
      invFun := torsionAction A d τ⁻¹
      left_inv := fun X => by
        rw [←torsionAction_mul,inv_mul_cancel]
        exact Subtype.ext (conjugate_one _)
      right_inv := fun X => by
        rw [←torsionAction_mul,mul_inv_cancel]
        exact Subtype.ext (conjugate_one _) }
  let X : MTorsion A d := ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr hp⟩
  have he (n : ℕ) : torsionAction A d (τ^n) X = (g^n) X := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero]
      exact Subtype.ext (conjugate_one _)
    | succ n ih =>
      rw [pow_succ',pow_succ',torsionAction_mul,ih]
      rfl
  have h := he (auxiliaryPower A d)
  rw [auxiliaryPower,pow_card_eq_one'] at h
  exact congrArg Subtype.val h

theorem equal_power_actions (σ : L ≃ₐ[B] L) (τ : L ≃ₐ[F] L)
    (h : ∀ x, τ x = σ x) (n : ℕ) (x : L) : (τ^n) x = (σ^n) x := by
  induction n with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ n ih => rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,h,ih]

end MazurQuotient

end
end FrobIteration

section FrobCMAction

/-!
The trace description of a complex multiplication endomorphism gives
commutation after a quadratic extension once the auxiliary torsion
has been fixed. Restriction to the varying torsion level is functorial.
-/

open MazurLine WeierstrassCurve CMPeriod
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {F : Type} [Field F] [Algebra F L] {A : WeierstrassCurve F}
    {d m : ℕ} (c : Certificate (A.baseChange L) d)

def cmAction (m : ℕ) : MTorsion A m →+ MTorsion A m where
  toFun P := ⟨c.U P.val,AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [←map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp P.property,map_zero])⟩
  map_zero' := Subtype.ext (map_zero c.U)
  map_add' P Q := Subtype.ext (map_add c.U P.val Q.val)

theorem cmAction_sq (P : MTorsion A m) :
    cmAction c m (cmAction c m P) + (d:ℤ) • P = 0 := by
  rw [natCast_zsmul]
  exact Subtype.ext (c.sq P.val)

theorem cmAction_commute (τ : L ≃ₐ[F] L)
    (hfix : ∀ P : Points A, d • P = 0 → conjugate A τ P = P) (X : MTorsion A m) :
    torsionAction A m (τ^2) (cmAction c m X) = cmAction c m (torsionAction A m (τ^2) X) := by
  have hs : (∀ P, conjugate A τ (c.U P) = c.U (conjugate A τ P)) ∨
      (∀ P, conjugate A τ (c.U P) = -c.U (conjugate A τ P)) :=
    c.sign_map τ hfix
  apply Subtype.ext
  change conjugate A (τ^2) (c.U X.val) = c.U (conjugate A (τ^2) X.val)
  rw [sq,conjugate_mul,conjugate_mul]
  rcases hs with h | h
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

variable {B : Type} [Field B] [Algebra B L] {E : WeierstrassCurve B}
    {R T : Points E} {p r : ℕ}

include c in
theorem ratio_from_cm (χ : Characters m R) (basis : MazurTate.LineBasis m R T)
    (hp : p.Prime) (hm : m = p^(r+1)) (hns : ¬ IsSquare (-(d : ZMod p)))
    (σ : L ≃ₐ[B] L) (τ : L ≃ₐ[F] L)
    (hfix : ∀ P : Points A, d • P = 0 → conjugate A τ P = P)
    (e : MTorsion E m ≃+ MTorsion A m)
    (he : ∀ X, e (torsionAction E m σ X) = torsionAction A m τ (e X)) :
    χ.ratio (σ^2) = 1 := by
  let U := e.symm.toAddMonoidHom.comp ((cmAction c m).comp e.toAddMonoidHom)
  have hU (X : MTorsion E m) : e (U X) = cmAction c m (e X) := e.apply_symm_apply _
  refine χ.ratio_eq_one_of_commute basis hp hm _ U (d := (d:ℤ)) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    exact hns
  · intro X
    apply e.injective
    rw [map_add,hU,hU,map_zsmul,map_zero,cmAction_sq]
  · intro X
    apply e.injective
    have he' (Y : MTorsion E m) : e (torsionAction E m (σ^2) Y) =
        torsionAction A m (τ^2) (e Y) := by
      rw [sq,sq,torsionAction_mul,torsionAction_mul,he,he]
    rw [he',hU,hU,he',cmAction_commute c τ hfix]

end MazurQuotient

end
end FrobCMAction
