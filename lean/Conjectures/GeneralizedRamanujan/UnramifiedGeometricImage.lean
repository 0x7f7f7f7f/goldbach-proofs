import Mathlib
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.SolePole
import Conjectures.GeneralizedRamanujan.CuspidalPeriodLattice.Arithmetic
import Conjectures.GeneralizedRamanujan.FiniteCharacterSeparation
import Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift
import Conjectures.GeneralizedRamanujan.InertiaOnConstants
import Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness.Lattices

/- SPDX-License-Identifier: Apache-2.0
   An elementary class-group argument for geometric finiteness, EDGE IV C3.
   Finite characters can be twisted to split a given place. For each
   resulting cyclic extension, compute the index of the difference
   operator on its S-unit lattice. Hilbert 90 and unramified descent
   bound the index in terms of F alone. This avoids any assumption on
   the size of k relative to the full field of constants.
-/

section
namespace UGI
noncomputable section
open Field ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3
open IsLocalRing

/- Restrict the absolute Galois action to the finite field of cardinality
   q^(d*n), where q is the prime characteristic, q^d the residue cardinality
   and n the order of the prescribed value. Arithmetic Frobenius acts there
   as the d-th power of prime Frobenius. Inversion preserves its order. -/
namespace Constant

theorem char_order {H : Type} [Group H] [Finite H] [IsCyclic H]
    (x : H) (z : ℂˣ) (he : orderOf x = orderOf z) :
    ∃ f : H →* ℂˣ, f x = z := by
  let _ : CommGroup H := IsCyclic.commGroup
  let U := Subgroup.zpowers x
  choose a ha using fun u : U => Subgroup.mem_zpowers_iff.mp u.property
  have law (i j : ℤ) (h : x ^ i = x ^ j) : z ^ i = z ^ j := by
    rw [zpow_eq_zpow_iff_modEq,← he]
    exact zpow_eq_zpow_iff_modEq.mp h
  let χ : U →* ℂˣ :=
    { toFun := fun u => z ^ a u
      map_one' := (law _ 0 ((ha _).trans (zpow_zero x).symm)).trans (zpow_zero z)
      map_mul' := fun u v => by
        rw [← zpow_add]
        apply law
        rw [zpow_add,ha,ha,ha]
        rfl }
  obtain ⟨f,hf⟩ := MonoidHom.domRestrict_surjective ℂ U χ
  let u : U := ⟨x,Subgroup.mem_zpowers x⟩
  have h : f x = z ^ a u := DFunLike.congr_fun hf u
  exact ⟨f,h.trans ((law _ 1 ((ha u).trans (zpow_one x).symm)).trans (zpow_one z))⟩

theorem positive_order {H : Type} [Group H] (χ : H →* ℂˣ) (hf : (Set.range χ).Finite) (x : H) :
    0 < orderOf (χ x) := by
  let _ : Finite χ.range := hf.to_subtype
  exact orderOf_pos_iff.mpr (χ.range.subtype.isOfFinOrder
    (isOfFinOrder_of_finite (χ.rangeRestrict x)))

variable {F : Type} [Field F]

theorem continuous_restrict {L : Type} [Finite L] [Field L] [Algebra L (AlgebraicClosure F)]
    (f : absoluteGaloisGroup F →* ℂˣ)
    (h : ∀ g : absoluteGaloisGroup F, (∀ x : L,
      (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) (algebraMap L (AlgebraicClosure F) x) =
        algebraMap L (AlgebraicClosure F) x) → f g = 1) : Continuous f := by
  let U (x : L) := {g : absoluteGaloisGroup F |
      (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) (algebraMap L (AlgebraicClosure F) x) =
        algebraMap L (AlgebraicClosure F) x}
  have hopen : IsOpen (⋂ x : L, U x) :=
    isOpen_iInter_of_finite fun x => stabilizer_isOpen_of_isIntegral (K := F) (algebraMap L _ x)
  have hm : (1 : absoluteGaloisGroup F) ∈ ⋂ x : L, U x := Set.mem_iInter.mpr (fun _ => rfl)
  apply continuous_of_continuousAt_one f
  apply (continuousAt_const (y := f 1)).congr
  filter_upwards [hopen.mem_nhds hm] with g hg
  exact (map_one f).trans (h g (Set.mem_iInter.mp hg)).symm

end Constant

namespace Constant
variable {F : Type} [Field F]

def Geometric (g : absoluteGaloisGroup F) : Prop :=
  ∀ (q n : ℕ) [ExpChar (AlgebraicClosure F) q], 1 < q^n →
    ∀ x : AlgebraicClosure F, x^(q^n) = x →
      (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) x = x

theorem finite_twist (K L : Type) [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K F] [Algebra K L] {v : C3.Place F} (p : PlaceLift v) (z : ℂˣ)
    {d : ℕ} (hd : 0 < d) (hcard : Nat.card (ResidueField v.val) = Fintype.card K ^ d)
    (hdegree : Module.finrank K L = d * orderOf z)
    {q n : ℕ} [ExpChar (AlgebraicClosure F) q] (hL : Nat.card L = q^n) :
    ∃ ψ : absoluteGaloisGroup F →ₜ* ℂˣ, (Set.range ψ).Finite ∧ ψ p.frob.val = z ∧
      (∀ w : C3.Place F, ∀ r : PlaceLift w, ∀ a : r.frame.degree.ker, ψ (r.toGlobal a.val) = 1) ∧
      ∀ g : absoluteGaloisGroup F, Geometric g → ψ g = 1 := by
  classical
  let i : L →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := i.toRingHom.toAlgebra
  let _ : IsScalarTower K L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun y => (i.commutes y).symm
  let ρ : absoluteGaloisGroup F →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K (S := F) (A := AlgebraicClosure F))
  have comm (g : absoluteGaloisGroup F) (x : L) : i (ρ g x) =
      (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) (i x) :=
    AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalarsHom K g) L x
  have algebraic (x : L) : IsAlgebraic K (i x) := (Algebra.IsAlgebraic.isAlgebraic x).algHom i
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let y : absoluteGaloisGroup F := p.frob.val
  have hf : ρ y⁻¹ = fr ^ d := by
    apply AlgEquiv.ext
    intro x
    apply i.injective
    change i (ρ y⁻¹ x) = i ((fr ^ d) x)
    rw [comm,AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,map_pow]
    exact (LegGeometry.inverse_frob_constants p (algebraic x)).trans (by rw [hcard])
  have ho : orderOf (ρ y) = orderOf z := by
    have e : orderOf fr = d * orderOf z :=
      (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L).trans hdegree
    rw [← orderOf_inv,← map_inv,hf,orderOf_pow_of_dvd hd.ne' (by rw [e];exact dvd_mul_right _ _),
      e,Nat.mul_div_cancel_left _ hd]
  obtain ⟨φ,hφ⟩ := char_order _ _ ho
  let χ := φ.comp ρ
  have killed (g : absoluteGaloisGroup F)
      (hg : ∀ x : L, (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) (i x) = i x) :
      χ g = 1 := by
    have he : ρ g = 1 := by
      apply AlgEquiv.ext
      exact fun x => i.injective ((comm g x).trans (hg x))
    exact (congrArg φ he).trans (map_one _)
  let ψ : absoluteGaloisGroup F →ₜ* ℂˣ := ⟨χ,continuous_restrict (L := L) χ killed⟩
  refine ⟨ψ,(Set.finite_range φ).subset ?_,hφ,?_,?_⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨ρ g,rfl⟩
  · intro w r a
    obtain ⟨b,hb⟩ := (Set.ext_iff.mp r.inertiaRange a.val).mpr a.property
    rw [←hb]
    apply killed
    exact fun x => LegGeometry.inertia_constants r.A b (algebraic x)
  · intro g hg
    apply killed
    intro x
    let _ := Fintype.ofFinite L
    have hq : 1 < q^n := by rw [← hL,Nat.card_eq_fintype_card];exact Fintype.one_lt_card
    apply hg q n hq
    rw [← map_pow,← hL,Nat.card_eq_fintype_card,FiniteField.pow_card]

end Constant

theorem constant_twist (F k : Type) [Field F] [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : C3.Place F) (p : PlaceLift v)
    (χ : absoluteGaloisGroup F →ₜ* ℂˣ) (hf : (Set.range χ).Finite) :
    ∃ ψ : absoluteGaloisGroup F →ₜ* ℂˣ, (Set.range ψ).Finite ∧ ψ p.frob.val = χ p.frob.val ∧
      (∀ w : C3.Place F, ∀ r : PlaceLift w, ∀ a : r.frame.degree.ker, ψ (r.toGlobal a.val) = 1) ∧
      ∀ g : absoluteGaloisGroup F, (∀ (q n : ℕ) [ExpChar (AlgebraicClosure F) q], 1 < q^n →
        ∀ x : AlgebraicClosure F, x^(q^n) = x →
          (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) x = x) → ψ g = 1 := by
  have hp : (ringChar F).Prime := by
    rw [← Algebra.ringChar_eq (RatFunc k) F,← Algebra.ringChar_eq k (RatFunc k)]
    exact (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right
      (CharP.ringChar_ne_zero_of_finite k)
  let q := ringChar F
  let _ : Fact q.Prime := ⟨hp⟩
  let _ : Algebra (ZMod q) F := ZMod.algebra F q
  let _ : CharP (AlgebraicClosure F) q := CharP.congr _ (Algebra.ringChar_eq F _).symm
  let _ := FrobWork.residue_finite F k v
  let _ := Fintype.ofFinite (ResidueField v.val)
  let _ : CharP (ResidueField v.val) q :=
    CharP.congr _ (FrobWork.residue_characteristic v.val hp)
  obtain ⟨d,_,hd⟩ := FiniteField.card (ResidueField v.val) q
  let y : absoluteGaloisGroup F := p.frob.val
  let n := orderOf (χ y)
  have hn : 0 < n := Constant.positive_order χ.toMonoidHom hf y
  have hdn : (d:ℕ) * n ≠ 0 := (Nat.mul_pos d.pos hn).ne'
  let L := GaloisField q ((d:ℕ) * n)
  have hdeg : Module.finrank (ZMod q) L = (d:ℕ) * n := GaloisField.finrank q hdn
  have hcard : Nat.card (ResidueField v.val) = Fintype.card (ZMod q) ^ (d:ℕ) := by
    rw [Nat.card_eq_fintype_card,ZMod.card,hd]
  exact Constant.finite_twist (ZMod q) L p (χ y) d.pos hcard hdeg (GaloisField.card q _ hdn)

end
end UGI
end

section
namespace UGI
noncomputable section
open Field ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3
open IsLocalRing

theorem of_uniform_power (F k : Type) [Field F] [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (δ : absoluteGaloisGroup F →* ℂ)
    (hd : Continuous (fun g => ι.symm (δ g))) (N : ℕ) (hN : 0 < N)
    (p : ∀ v : C3.Place F, PlaceLift v) (v : C3.Place F)
    (bound : ∀ χ : absoluteGaloisGroup F →ₜ* ℂˣ, (Set.range χ).Finite →
      (∀ s : C3.Place F, ∀ a : (p s).frame.degree.ker, χ ((p s).toGlobal a.val) = 1) →
      χ (p v).frob.val = 1 → ∀ g, χ g ^ N = 1)
    (hu : ∀ s : C3.Place F, ∀ a : (p s).frame.degree.ker, δ ((p s).toGlobal a.val) = 1) :
    Set.Finite (δ '' {g | ∀ (q n : ℕ) [ExpChar (AlgebraicClosure F) q], 1 < q^n →
      ∀ x : AlgebraicClosure F, x^(q^n) = x →
        (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) x = x}) := by
  classical
  let _ : CompactSpace (absoluteGaloisGroup F) := FrobWork.compact_aut F
  let U := (PadicAlgCl ℓ)ˣ
  let _ : TotallyDisconnectedSpace (PadicAlgCl ℓ)ˣ := by
    rw [totallyDisconnectedSpace_iff]
    exact isTotallyDisconnected_of_image Units.continuous_val.continuousOn
      Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let original := ι.symm.toMonoidHom.comp δ
  have hcont : Continuous original.toHomUnits := by
    refine Units.continuous_iff.mpr ⟨hd,?_⟩
    exact hd.comp continuous_inv
  let ρ : absoluteGaloisGroup F →ₜ* U := ⟨original.toHomUnits,hcont⟩
  have hker (s : C3.Place F) (a : (p s).frame.degree.ker) :
      (p s).toGlobal a.val ∈ ρ.toMonoidHom.ker := by
    apply Units.ext
    change ι.symm (δ ((p s).toGlobal a.val)) = 1
    rw [hu,map_one]
  have pow (g : absoluteGaloisGroup F) (hg : Constant.Geometric g) :
      ρ (g^N) = 1 := by
    apply (Conjectures.GeneralizedRamanujan.FiniteCharacterSeparation
      (absoluteGaloisGroup F) U ρ (g^N)).mpr
    intro χ hf hle
    obtain ⟨ψ,hψ,he,hi,hh⟩ := constant_twist F k v (p v) χ hf
    let τ := χ / ψ
    have hτ : (Set.range τ).Finite := by
      apply (Set.Finite.image2 (fun x y => x / y) hf hψ).subset
      rintro _ ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
    have hs (s : C3.Place F) (a : (p s).frame.degree.ker) :
        τ ((p s).toGlobal a.val) = 1 := by
      have e : χ ((p s).toGlobal a.val) = 1 := hle (hker s a)
      change χ _ / ψ _ = 1
      rw [e,hi,div_one]
    have hv : τ (p v).frob.val = 1 := by
      change χ _ / ψ _ = 1
      rw [he,div_self']
    have h := bound τ hτ hs hv g
    change (χ g / ψ g)^N = 1 at h
    rw [hh _ hg,div_one] at h
    rw [map_pow,h]
  let _ : NeZero N := ⟨hN.ne'⟩
  apply (Set.finite_range (fun z : rootsOfUnity N ℂ => z.val.val)).subset
  rintro _ ⟨g,hg,rfl⟩
  have he : δ g ^ N = 1 := by
    have h : ι.symm (δ (g^N)) = 1 := congrArg Units.val (pow g hg)
    rw [map_pow] at h
    exact (map_eq_one_iff ι.symm ι.symm.injective).mp h
  have hm : δ.toHomUnits g ∈ rootsOfUnity N ℂ := by
    apply (mem_rootsOfUnity _ _).mpr
    exact Units.ext he
  exact ⟨⟨_,hm⟩,rfl⟩

end
end UGI
end

section
namespace UGI
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section

def covers {F L : Type} [Field F] [Field L] [Algebra F L] (v : Place F) (w : Place L) : Prop :=
  ∀ x : F, algebraMap F L x ∈ w.val ↔ x ∈ v.val

end
end UGI
end

section
namespace UGI
noncomputable section
open scoped Classical
open AlgebraicCurve
open ResearchSupport.Defs.Ramanujan

/- We use the finite degree-zero divisor class group proved in
   PureInnerClassFiniteness.Lattices. No rationality of the places
   or exactness of the chosen field of constants is assumed. -/
section
variable {k L : Type} [Field k] [Finite k] [Field L] [Algebra k L] [IsCurveOver k L]

theorem principal_multiple (h : StichtenothGenusExists k L) :
    ∃ m : ℕ, 0 < m ∧ ∀ D : Divisor k L, Divisor.degree D = 0 →
      ∃ u : Lˣ, ∀ w : AlgebraicCurve.Place k L, w.ord u.val = (m : ℤ) * D w := by
  let _ : Finite (Pic0 k L) := GRSingle.Scalar.finite_pic_zero h
  let _ := Fintype.ofFinite (Pic0 k L)
  let m := Fintype.card (Pic0 k L)
  refine ⟨m,Fintype.card_pos,fun D hD => ?_⟩
  let Z : Divisor.degZero (K := k) (F := L) := ⟨D,hD⟩
  have hm : Pic0.mk (m • Z) = 0 := by
    unfold Pic0.mk
    rw [QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero
  unfold Pic0.mk at hm
  have hp := (QuotientAddGroup.eq_zero_iff _).mp hm
  change Divisor.IsPrincipal (m • D) at hp
  obtain ⟨x,hx,he⟩ := hp
  refine ⟨Units.mk0 x hx,fun w => ?_⟩
  change w.ord x = _
  rw [← he,Finsupp.smul_apply,nsmul_eq_mul]

theorem affine_curve (h : StichtenothGenusExists k L) (v : AlgebraicCurve.Place k L) :
    ∃ T : Finset (Divisor k L), ∀ D : Divisor k L, ∃ E ∈ T, ∃ u : Lˣ,
      ∀ w : AlgebraicCurve.Place k L, w ≠ v → D w = E w + w.ord u.val := by
  obtain ⟨_,_,γ,_,hγ⟩ := h
  let d : ℤ := v.deg
  have hd : 0 < d := by dsimp [d]; exact_mod_cast GRSingle.Scalar.deg_pos v
  let c := |γ| + 1
  obtain ⟨M,hM⟩ := GRSingle.Scalar.effective_bound v ((c+1)*d)
  refine ⟨(Set.finite_Icc 0 M).toFinset, fun D => ?_⟩
  let q := Divisor.degree D / d - c
  let A : Divisor k L := D - Finsupp.single v q
  have ha : Divisor.degree A = Divisor.degree D % d + c*d := by
    rw [show A = _ from rfl,map_sub,Divisor.degree_single,Int.emod_def]
    change Divisor.degree D - (Divisor.degree D/d-c)*d = _
    ring
  have hp : 0 < ell A := by
    have ht := hγ.isMax A
    have hlo := Int.emod_nonneg (Divisor.degree D) hd.ne'
    have hc : γ < c := by dsimp [c]; exact lt_of_le_of_lt (le_abs_self γ) (by omega)
    have hp : 0 ≤ c := by dsimp [c];positivity
    have hl := le_mul_of_one_le_right hp (by omega : 1 ≤ d)
    omega
  let _ : Nontrivial (LSpace A) := Module.nontrivial_of_finrank_pos hp
  obtain ⟨x,hx⟩ := exists_ne (0 : LSpace A)
  have hne : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hbound := (mem_lSpace_iff_ord.mp x.property).resolve_left hne
  obtain ⟨P,hP,hpd⟩ := HasPrincipalDivisors.exists_divisor (K := k) x.val hne
  have hlow (w) : 0 ≤ (A+P) w := by
    rw [Finsupp.add_apply,hP]
    exact neg_le_iff_add_nonneg'.mp (hbound w)
  have hu : Divisor.degree (A+P) ≤ (c+1)*d := by
    rw [map_add,hpd,add_zero,ha,add_mul c 1 d,one_mul]
    have := Int.emod_lt_of_pos (Divisor.degree D) hd
    omega
  refine ⟨A+P,(Set.Finite.mem_toFinset _).mpr ⟨hlow,hM _ hlow hu⟩,
    (Units.mk0 x.val hne)⁻¹,fun w hw => ?_⟩
  rw [Finsupp.add_apply,hP,Units.val_inv_eq_inv_val,AlgebraicCurve.Place.ord_inv]
  change D w = (D - Finsupp.single v q) w + w.ord x.val + -w.ord x.val
  rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne hw,sub_zero,add_neg_cancel_right]

end

variable (k : Type) [Field k] [Finite k] {L : Type} [Field L]
  [Algebra (RatFunc k) L] [FunctionField k L]

theorem difference_unit (o : C3.NormalizedOrders L)
    (s t : ResearchSupport.Defs.Ramanujan.Place L) (h : C3.placeDegree k s = C3.placeDegree k t) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : Lˣ, ∀ v : ResearchSupport.Defs.Ramanujan.Place L,
      (o.ord v (Units.map (embedLocal v).toMonoidHom u)).toAdd =
        (if v = s then (m:ℤ) else 0) - (if v = t then (m:ℤ) else 0) := by
  let _ : Algebra k L := Algebra.compHom L (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := GRPeriods.placeIso (F := L) k
  obtain ⟨z,hz,hfd,hsep⟩ := coordinateFromLocalParameter (e s)
  let _ := AlgebraicCurve.isCurveOver_of_transcendental hz hfd hsep
  obtain ⟨m,hm,H⟩ := principal_multiple (genusFromParameter (e s) z hz hfd hsep)
  have eq : (e s).deg = (e t).deg :=
    (GRPeriods.degree_at_place k s).symm.trans (h.trans (GRPeriods.degree_at_place k t))
  let D : Divisor k L := Finsupp.single (e s) 1 - Finsupp.single (e t) 1
  obtain ⟨u,hu⟩ := H D (by rw [show D = _ from rfl,map_sub,Divisor.degree_single,
    Divisor.degree_single,eq,sub_self])
  refine ⟨m,hm,u,fun v => ?_⟩
  rw [GRPeriods.on_rational k]
  change (e v).ord u.val = _
  rw [hu,show D = _ from rfl,Finsupp.sub_apply,mul_sub]
  simp [Finsupp.single_apply,eq_comm]

theorem affine_reps (k : Type) [Field k] [Finite k] {L : Type} [Field L]
    [Algebra (RatFunc k) L] [FunctionField k L] (o : C3.NormalizedOrders L) (v : ResearchSupport.Defs.Ramanujan.Place L) :
    ∃ T : Finset (ResearchSupport.Defs.Ramanujan.Place L →₀ ℤ),
      ∀ D : ResearchSupport.Defs.Ramanujan.Place L →₀ ℤ, ∃ E ∈ T, ∃ u : Lˣ,
        ∀ w : ResearchSupport.Defs.Ramanujan.Place L, w ≠ v →
          D w = E w + (o.ord w (Units.map (embedLocal w).toMonoidHom u)).toAdd := by
  let _ : Algebra k L := Algebra.compHom L (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := GRPeriods.placeIso (F := L) k
  obtain ⟨z,hz,hfd,hsep⟩ := coordinateFromLocalParameter (e v)
  let _ := AlgebraicCurve.isCurveOver_of_transcendental hz hfd hsep
  obtain ⟨T,hT⟩ := affine_curve (genusFromParameter (e v) z hz hfd hsep) (e v)
  refine ⟨T.image (Finsupp.domCongr e.symm),fun D => ?_⟩
  obtain ⟨E,hE,u,hu⟩ := hT (Finsupp.domCongr e D)
  refine ⟨_,Finset.mem_image_of_mem _ hE,u,fun w hw => ?_⟩
  rw [GRPeriods.on_rational k]
  simpa [Finsupp.domCongr_apply,e] using hu (e w) (e.injective.ne hw)

end
end UGI
end

section
namespace UGI
noncomputable section
open ResearchSupport.Defs.Ramanujan
open Multiplicative
open scoped Classical

section orders
variable {F : Type} [Field F]

def valOrd (o : C3.NormalizedOrders F) (v : Place F) : Fˣ →* Multiplicative ℤ :=
  (o.ord v).comp (Units.map (embedLocal v).toMonoidHom)

def ν (o : C3.NormalizedOrders F) (v : Place F) (x : Fˣ) : ℤ := (valOrd o v x).toAdd

theorem ν_mul (o : C3.NormalizedOrders F) (v : Place F) (x y : Fˣ) :
    ν o v (x*y) = ν o v x + ν o v y := by
  simp only [ν,map_mul,toAdd_mul]

theorem ν_inv (o : C3.NormalizedOrders F) (v : Place F) (x : Fˣ) :
    ν o v x⁻¹ = -ν o v x := by
  simp only [ν,map_inv,toAdd_inv]

theorem ν_div (o : C3.NormalizedOrders F) (v : Place F) (x y : Fˣ) :
    ν o v (x/y) = ν o v x - ν o v y := by
  rw [div_eq_mul_inv,ν_mul,ν_inv,sub_eq_add_neg]

theorem ν_mem (o : C3.NormalizedOrders F) (v : Place F) (x : Fˣ) :
    0 ≤ ν o v x ↔ x.val ∈ v.val := by
  change 0 ≤ (o.ord v (Units.map (embedLocal v).toMonoidHom x)).toAdd ↔ _
  rw [o.integral]
  change Valued.v (embedLocal v x.val) ≤ 1 ↔ _
  rw [localValue,ValuationSubring.valuation_le_one_iff]

theorem ν_one (o : C3.NormalizedOrders F) (v : Place F) : ∃ x : Fˣ, ν o v x = 1 := by
  obtain ⟨x,hx⟩ := o.onto v (ofAdd 1)
  obtain ⟨a,ha⟩ := v.val.valuation_surjective (Valued.v x.val)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact (Valued.v.pos_iff.mpr x.ne_zero).ne ha
  let b := Units.mk0 a ha0
  let j := Units.map (embedLocal v).toMonoidHom b
  have ev : Valued.v j.val = Valued.v x.val := (localValue v a).trans ha
  have ez := GRPeriods.normalized_value o v (j * x⁻¹) (by
    rw [Units.val_mul,map_mul,ev,Units.val_inv_eq_inv_val,map_inv₀,
      mul_inv_cancel₀ (Valued.v.pos_iff.mpr x.ne_zero).ne'])
  rw [map_mul,map_inv,hx,toAdd_mul,toAdd_inv] at ez
  change ν o v b + -(1:ℤ) = 0 at ez
  exact ⟨b, by omega⟩

theorem same_order {A : Type} [Group A] (f g : A →* Multiplicative ℤ)
    (h : ∀ x, 0 ≤ (f x).toAdd ↔ 0 ≤ (g x).toAdd)
    (hf : ∃ x, (f x).toAdd = 1) (hg : ∃ x, (g x).toAdd = 1) (x : A) :
    (f x).toAdd = (g x).toAdd := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  have hz (y : A) (hy : (f y).toAdd = 0) : (g y).toAdd = 0 := by
    have h₁ := (h y).mp hy.ge
    have h₂ := h y⁻¹
    rw [map_inv f,map_inv g,toAdd_inv,toAdd_inv,hy,neg_zero] at h₂
    exact le_antisymm (neg_nonneg.mp (h₂.mp le_rfl)) h₁
  have rel (y : A) : (g y).toAdd = (f y).toAdd * (g u).toAdd := by
    have he := hz (y * (u ^ ((f y).toAdd))⁻¹) (by
      rw [map_mul,map_inv,map_zpow,toAdd_mul,toAdd_inv,toAdd_zpow,hu]
      simp)
    rw [map_mul,map_inv,map_zpow,toAdd_mul,toAdd_inv,toAdd_zpow,zsmul_eq_mul,Int.cast_id] at he
    exact sub_eq_zero.mp he
  have hdiv : (g u).toAdd ∣ (1:ℤ) :=
    ⟨_, (hv.symm.trans (rel v)).trans (mul_comm _ _)⟩
  have hpos := (h u).mp (by rw [hu];decide)
  have hz' := ne_zero_of_dvd_ne_zero (one_ne_zero (α:=ℤ)) hdiv
  have hle := Int.le_of_dvd (by decide : (0:ℤ) < 1) hdiv
  rw [rel x,show (g u).toAdd = 1 by omega, mul_one]

end orders

section move
variable {F L : Type} [Field F] [Field L] [Algebra F L]

def upU (F L : Type) [Field F] [Field L] [Algebra F L] : Fˣ →* Lˣ :=
  Units.map (algebraMap F L).toMonoidHom

def actU (g : Gal(L/F)) : Lˣ →* Lˣ := Units.map g.toAlgHom.toMonoidHom

theorem actU_mul (g h : Gal(L/F)) (x : Lˣ) :
    actU g (actU h x) = actU (g*h) x := by
  apply Units.ext
  rfl

theorem actU_up (g : Gal(L/F)) (x : Fˣ) :
    actU g (upU F L x) = upU F L x := Units.ext (g.commutes x.val)

def subEquiv (A : ValuationSubring L) (g : Gal(L/F)) :
    A.comap g.toAlgHom.toRingHom ≃+* A where
  toFun x := ⟨g x.val,x.property⟩
  invFun x := ⟨g.symm x.val, show g (g.symm x.val) ∈ A by rw [g.apply_symm_apply]; exact x.property⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv x := Subtype.ext (g.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)
  map_add' x y := Subtype.ext (map_add g x.val y.val)

def movePlace (w : Place L) (g : Gal(L/F)) : Place L :=
  ⟨w.val.comap g.toAlgHom.toRingHom, by
    let : IsDiscreteValuationRing w.val := w.property
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (subEquiv w.val g).symm⟩

theorem move_degree (k : Type) [Field k] [Finite k] (w : Place L) (g : Gal(L/F)) :
    C3.placeDegree k (movePlace w g) = C3.placeDegree k w := by
  unfold C3.placeDegree
  exact congrArg (Nat.log (Nat.card k)) (Nat.card_congr
    (IsLocalRing.ResidueField.mapEquiv (subEquiv w.val g)).toEquiv)

theorem move_covers {v : Place F} {w : Place L} (hw : covers v w) (g : Gal(L/F)) :
    covers v (movePlace w g) := by
  intro x
  change g (algebraMap F L x) ∈ w.val ↔ _
  rw [g.commutes,hw]

theorem below_unique {v s : Place F} {w : Place L} (hv : covers v w) (hs : covers s w) :
    v = s := by
  apply Subtype.ext
  ext x
  exact (hv x).symm.trans (hs x)

theorem move_inj {w : Place L}
    (h : ∀ g : Gal(L/F), (∀ x : L, g x ∈ w.val ↔ x ∈ w.val) → g = 1) :
    Function.Injective (movePlace (F:=F) w) := by
  intro a b e
  apply mul_inv_eq_one.mp
  apply h
  intro x
  have eq : a (b.symm x) ∈ w.val ↔ b (b.symm x) ∈ w.val :=
    show b.symm x ∈ (movePlace w a).val ↔ b.symm x ∈ (movePlace w b).val by rw [e]
  rw [b.apply_symm_apply] at eq
  exact eq

theorem move_order (o : C3.NormalizedOrders L) (w : Place L) (g : Gal(L/F)) (x : Lˣ) :
    ν o (movePlace w g) x = ν o w (actU g x) := by
  apply same_order (valOrd o (movePlace w g)) ((valOrd o w).comp (actU g)) _ (ν_one o _) _ x
  · intro y
    change 0 ≤ ν o (movePlace w g) y ↔ 0 ≤ ν o w (actU g y)
    rw [ν_mem,ν_mem]
    rfl
  · obtain ⟨u,hu⟩ := ν_one o w
    refine ⟨actU g.symm u,?_⟩
    change ν o w (actU g (actU g.symm u)) = 1
    rwa [show actU g (actU g.symm u) = u from Units.ext (g.apply_symm_apply u.val)]

theorem unram_order (o : C3.NormalizedOrders F) (O : C3.NormalizedOrders L)
    {v : Place F} {w : Place L} (hw : covers v w)
    (hu : ∃ u : Fˣ, ν O w (upU F L u) = 1) (x : Fˣ) :
    ν o v x = ν O w (upU F L x) := by
  apply same_order (valOrd o v) ((valOrd O w).comp (upU F L)) _ (ν_one o v) hu x
  intro y
  change 0 ≤ ν o v y ↔ 0 ≤ ν O w (upU F L y)
  rw [ν_mem,ν_mem]
  exact (hw y.val).symm

end move
end
end UGI
end

section
namespace UGI
noncomputable section
open Finset

/- For the integral augmentation lattice, the difference operator is injective.
   Passing to any invariant subgroup of finite index preserves the relative
   index of the image, by computing the index in two towers. -/
namespace Aug

variable {G : Type} [Group G] [Fintype G]

def zeroSum (G : Type) [Fintype G] : AddSubgroup (G → ℤ) :=
  AddMonoidHom.ker
    ({ toFun := fun f => ∑ g, f g
       map_zero' := by simp
       map_add' := by intro f h; simp only [Pi.add_apply,Finset.sum_add_distrib] } :
     (G → ℤ) →+ ℤ)

def diff (σ : G) : (G → ℤ) →+ (G → ℤ) where
  toFun f g := f (σ*g) - f g
  map_zero' := by ext; simp
  map_add' := by intro f h; funext g; simp only [Pi.add_apply]; abel

theorem diff_le (σ : G) : (zeroSum G).map (diff σ) ≤ zeroSum G := by
  rintro _ ⟨f,_,rfl⟩
  change ∑ g, (f (σ*g) - f g) = 0
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.mulLeft σ) f

theorem diff_inj (σ : G) (hσ : ∀ g : G, ∃ i : ℤ, σ ^ i = g) :
    Set.InjOn (diff σ) (zeroSum G : Set (G → ℤ)) := by
  intro f hf h hh he
  let q := f - h
  have hz : diff σ q = 0 := by rw [show q = f-h from rfl,map_sub,he,sub_self]
  let S : Subgroup G :=
    { carrier := {x | ∀ y, q (x*y) = q y}
      one_mem' := fun y => by rw [one_mul]
      mul_mem' := fun {x y} hx hy z => by rw [mul_assoc,hx,hy]
      inv_mem' := fun {x} hx y => by simpa using (hx (x⁻¹*y)).symm }
  have hm : σ ∈ S := fun y => sub_eq_zero.mp (congrFun hz y)
  have hq : q = fun _ => q 1 := by
    funext x
    obtain ⟨i,rfl⟩ := hσ x
    have hi : ∀ y, q (σ^i*y) = q y := S.zpow_mem hm i
    simpa using hi 1
  have hs : ∑ x, q x = 0 := (zeroSum G).sub_mem hf hh
  rw [hq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have heq : q 1 = 0 := (mul_eq_zero.mp hs).resolve_left (by positivity)
  apply sub_eq_zero.mp
  change q = 0
  rw [hq,heq]
  rfl

variable [DecidableEq G]

def edge (g : G) : G → ℤ := Pi.single g 1 - Pi.single 1 1

theorem edge_sum (g : G) : edge g ∈ zeroSum G := by
  change ∑ x, edge g x = 0
  simp [edge,Pi.single_apply,Finset.sum_sub_distrib]

theorem edge_expand {f : G → ℤ} (hf : f ∈ zeroSum G) :
    ∑ g : G, f g • edge g = f := by
  have hz : ∑ g, f g = 0 := hf
  simp only [edge,smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hz,zero_smul,sub_zero]
  funext g
  rw [Finset.sum_apply,Finset.sum_eq_single g]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem finite_relindex (M : AddSubgroup (G → ℤ))
    (hm : ∀ g h : G, ∃ n : ℕ, 0 < n ∧ n • (Pi.single g (1:ℤ) - Pi.single h 1) ∈ M) :
    M.relIndex (zeroSum G) ≠ 0 := by
  choose d hd he using fun g => hm g 1
  let N := ∏ g : G, d g
  have hp : 0 < N := Finset.prod_pos (fun g _ => hd g)
  have hm' (g : G) : N • edge g ∈ M := by
    obtain ⟨b,hb⟩ := (show d g ∣ N from Finset.dvd_prod_of_mem d (Finset.mem_univ g))
    rw [hb,mul_comm,mul_smul]
    exact M.nsmul_mem (he g) b
  have hle : (zeroSum G).map (nsmulAddMonoidHom N) ≤ M := by
    rintro _ ⟨f,hf,rfl⟩
    change N • f ∈ M
    rw [← edge_expand hf,Finset.smul_sum]
    apply M.sum_mem
    intro g _
    rw [smul_comm]
    exact M.zsmul_mem (hm' g) _
  intro hz
  have h := AddSubgroup.relIndex_eq_zero_of_le_left hle hz
  rw [AddSubgroup.relIndex_map_nsmul] at h
  exact (pow_ne_zero _ hp.ne') h

section
variable {R : Type} [AddCommGroup R]

theorem equiv_index (A M : AddSubgroup R) (d : R →+ R) (h : M ≤ A)
    (hi : Set.InjOn d (A : Set R)) (ha : A.map d ≤ A) (hm : M.map d ≤ M)
    (hf : M.relIndex A ≠ 0) : (M.map d).relIndex M = (A.map d).relIndex A := by
  have eq : (M.map d).comap d ⊓ A = M := by
    apply le_antisymm
    · rintro x ⟨⟨y,hy,he⟩,hx⟩
      exact hi (h hy) hx he ▸ hy
    · exact fun x hx => ⟨⟨x,hx,rfl⟩,h hx⟩
  have e : (M.map d).relIndex (A.map d) = M.relIndex A := by
    rw [← AddSubgroup.relIndex_comap,← AddSubgroup.inf_relIndex_right,eq]
  apply mul_right_cancel₀ hf
  rw [AddSubgroup.relIndex_mul_relIndex _ _ _ hm h,mul_comm,← e]
  exact (AddSubgroup.relIndex_mul_relIndex _ _ _ (AddSubgroup.map_mono h) ha).symm

theorem transport {P Q : Type} [Nonempty Q] {I : Type} [Fintype I]
    (h : Nat.card P = Nat.card Q) (f : I ↪ P) : Nonempty (I ↪ Q) := by
  classical
  by_cases hq : Finite Q
  · have hp : Finite P := (Nat.card_ne_zero.mp (h.trans_ne (Nat.card_pos (α := Q)).ne')).2
    let _ := Fintype.ofFinite Q
    have hle : Nat.card I ≤ Nat.card Q := h ▸ Nat.card_le_card_of_injective f f.injective
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card] using hle
  · let _ : Infinite Q := ⟨hq⟩
    exact ⟨((Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding).trans
      (Infinite.natEmbedding Q)⟩

end

end Aug

namespace Aug

section
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The first moment of a zero-sum vector distinguishes the classes of the
simple differences. It vanishes on shifted differences of zero-sum vectors. -/
theorem edge_distinct (σ g h : G) (f : G → ℤ) (hf : f ∈ zeroSum G)
    (he : edge g - edge h = diff σ f) : g = h := by
  let F : (G → ℤ) → Additive G := fun v => ∑ x : G, v x • Additive.ofMul x
  have hz : ∑ x, f (σ*x) = 0 := (Equiv.sum_comp (Equiv.mulLeft σ) f).trans hf
  have e : ∑ x, f (σ*x) • Additive.ofMul x = ∑ x, f x • Additive.ofMul x := by
    have ht := Equiv.sum_comp (Equiv.mulLeft σ) (fun x => f x • Additive.ofMul x)
    change (∑ x, f (σ*x) • (Additive.ofMul σ + Additive.ofMul x)) =
      ∑ x, f x • Additive.ofMul x at ht
    simp only [smul_add,Finset.sum_add_distrib,←Finset.sum_smul,hz,zero_smul,zero_add] at ht
    exact ht
  have h0 : F (diff σ f) = 0 := by
    change (∑ x, (f (σ*x) - f x) • Additive.ofMul x) = 0
    rw [show (∑ x, (f (σ*x) - f x) • Additive.ofMul x) =
        ∑ x, (f (σ*x) • Additive.ofMul x - f x • Additive.ofMul x) from
          Finset.sum_congr rfl fun _ _ => sub_smul _ _ _,
        Finset.sum_sub_distrib,e,sub_self]
  have hs (x : G) : F (Pi.single x 1) = Additive.ofMul x := by
    unfold F
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  have hsub (x y : G → ℤ) : F (x - y) = F x - F y := by
    simp only [F, Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  rw [←he,edge,edge,hsub,hsub,hsub,hs,hs,hs,sub_sub_sub_cancel_right,sub_eq_zero] at h0
  exact h0

end

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem edge_embedding (σ : G) (hσ : ∀ g : G, ∃ i : ℤ, σ ^ i = g) :
    Nonempty (G ↪ (zeroSum G ⧸ ((zeroSum G).map (diff σ)).addSubgroupOf (zeroSum G))) := by
  let _ : IsCyclic G := ⟨σ,fun g => Subgroup.mem_zpowers_iff.mpr (hσ g)⟩
  let _ : CommGroup G := IsCyclic.commGroup
  let A := zeroSum G
  let E := (A.map (diff σ)).addSubgroupOf A
  let u : G → A := fun g => ⟨edge g,edge_sum g⟩
  refine ⟨⟨fun g => QuotientAddGroup.mk' E (u g),?_⟩⟩
  intro g h he
  have hm : u g - u h ∈ E := QuotientAddGroup.eq_iff_sub_mem.mp he
  obtain ⟨f,hf,he⟩ := AddSubgroup.mem_addSubgroupOf.mp hm
  exact edge_distinct σ g h f hf he.symm

end Aug

open Aug in
theorem lattice_reps {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (σ : G) (hσ : ∀ g : G, ∃ i : ℤ, σ ^ i = g)
    (M : AddSubgroup (G → ℤ)) (hs : ∀ f ∈ M, ∑ g, f g = 0)
    (hm : ∀ g h : G, ∃ n : ℕ, 0 < n ∧ n • (Pi.single g (1:ℤ) - Pi.single h 1) ∈ M)
    (hc : ∀ f ∈ M, (fun g => f (σ*g)) ∈ M) :
    ∃ v : G → G → ℤ, (∀ g, v g ∈ M) ∧
      ∀ g h, ∀ f ∈ M, v g - v h = (fun x => f (σ*x) - f x) → g = h := by
  let A := zeroSum G
  let D := diff σ
  let E := (A.map D).addSubgroupOf A
  let Y := (M.map D).addSubgroupOf M
  have hle : M ≤ A := fun f hf => hs f hf
  have hm' : M.map D ≤ M := by
    rintro _ ⟨f,hf,rfl⟩
    exact M.sub_mem (hc f hf) hf
  have he : Nat.card (A ⧸ E) = Nat.card (M ⧸ Y) :=
    (equiv_index A M D hle (diff_inj σ hσ) (diff_le σ) hm' (finite_relindex M hm)).symm
  obtain ⟨e⟩ := edge_embedding σ hσ
  obtain ⟨q⟩ := transport he e
  choose v hv using fun g : G => QuotientAddGroup.mk_surjective (q g)
  refine ⟨fun g => (v g).val,fun g => (v g).property,?_⟩
  intro g h f hf hfg
  apply q.injective
  rw [← hv g,← hv h]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.mem_addSubgroupOf.mpr ⟨f,hf,hfg.symm⟩

end
end UGI
end

section
namespace UGI
noncomputable section
open ResearchSupport.Defs.Ramanujan

theorem global_constants (k : Type) [Field k] [Finite k] {F : Type} [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] (o : C3.NormalizedOrders F) :
    {x : Fˣ | ∀ v : Place F,
      (o.ord v (Units.map (embedLocal v).toMonoidHom x)).toAdd = 0}.Finite := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v⟩ := GRSingle.Parameter.exists_place k F
  let e := GRPeriods.placeIso (F := F) k
  obtain ⟨z,hz,hfd,hsep⟩ := coordinateFromLocalParameter (e v)
  let _ := AlgebraicCurve.isCurveOver_of_transcendental hz hfd hsep
  let _ := finiteRegular (e v)
  let S := AlgebraicCurve.LSpace (0 : AlgebraicCurve.Divisor k F)
  have hs : (S : Set F).Finite := Set.finite_coe_iff.mp (Finite.of_injective
    (Module.finBasis k S).equivFun (Module.finBasis k S).equivFun.injective)
  apply (hs.preimage (Units.val_injective (α := F)).injOn).subset
  intro x hx
  apply AlgebraicCurve.mem_lSpace_iff_ord.mpr
  right
  intro w
  obtain ⟨u,rfl⟩ := e.surjective w
  have h := hx u
  rw [GRPeriods.on_rational k] at h
  change _ ≤ (GRPeriods.placeIso k u).ord x.val
  simp [h]

theorem finite_support (k : Type) [Field k] [Finite k] {F : Type} [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] (o : C3.NormalizedOrders F) (x : Fˣ) :
    {v : Place F | (o.ord v (Units.map (embedLocal v).toMonoidHom x)).toAdd ≠ 0}.Finite := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v⟩ := GRSingle.Parameter.exists_place k F
  let e := GRPeriods.placeIso (F := F) k
  obtain ⟨z,hz,hfd,hsep⟩ := coordinateFromLocalParameter (e v)
  let _ := AlgebraicCurve.isCurveOver_of_transcendental hz hfd hsep
  apply ((GRSingle.Scalar.order_support (k := k) x.val).preimage e.injective.injOn).subset
  intro w hw
  change (o.ord w (Units.map (embedLocal w).toMonoidHom x)).toAdd ≠ 0 at hw
  rw [GRPeriods.on_rational k] at hw
  exact hw

end
end UGI
end

section
namespace UGI
noncomputable section
open ResearchSupport.Defs.Ramanujan
open scoped Classical
variable {F L : Type} [Field F] [Field L] [Algebra F L]

/- S-units and their vector of orders at a completely split orbit. -/
def awayUnits (v : Place F) (O : C3.NormalizedOrders L) : Subgroup Lˣ where
  carrier := {u | ∀ s : Place F, s ≠ v → ∀ t : Place L, covers s t → ν O t u = 0}
  one_mem' := fun _ _ _ _ => by simp [ν]
  mul_mem' := fun {x y} hx hy s hs t ht => by rw [ν_mul,hx s hs t ht,hy s hs t ht,add_zero]
  inv_mem' := fun {x} hx s hs t ht => by rw [ν_inv,hx s hs t ht,neg_zero]

theorem away_act {v : Place F} {O : C3.NormalizedOrders L} {x : Lˣ}
    (hx : x ∈ awayUnits v O) (g : Gal(L/F)) : actU g x ∈ awayUnits v O := by
  intro s hs t ht
  rw [← move_order]
  exact hx s hs _ (move_covers ht g)

def logs (O : C3.NormalizedOrders L) (w : Place L) (x : Lˣ) (g : Gal(L/F)) : ℤ :=
  ν O w (actU g x)

theorem logs_div (O : C3.NormalizedOrders L) (w : Place L) (x y : Lˣ) :
    logs (F:=F) O w (x/y) = logs O w x - logs O w y := by
  funext g
  rw [Pi.sub_apply,logs,logs,logs,map_div,ν_div]

theorem logs_shift [IsCyclic Gal(L/F)] (O : C3.NormalizedOrders L)
    (w : Place L) (g : Gal(L/F)) (x : Lˣ) :
    logs (F:=F) O w (actU g x) = fun y => logs (F:=F) O w x (g*y) := by
  funext y
  have comm : y*g = g*y := (IsCyclic.commGroup (α:=Gal(L/F))).mul_comm y g
  simp only [logs,actU_mul,comm]

def logLat (v : Place F) (O : C3.NormalizedOrders L) (w : Place L) :
    AddSubgroup (Gal(L/F) → ℤ) :=
  AddMonoidHom.range
    ({ toFun := fun x => logs (F:=F) O w x.toMul.val
       map_zero' := by funext g; change ν O w (actU g 1) = 0; simp [ν]
       map_add' := by
         intro x y
         funext g
         change ν O w (actU g (x.toMul.val * y.toMul.val)) = _
         rw [map_mul,ν_mul]
         rfl } : Additive (awayUnits v O) →+ (Gal(L/F) → ℤ))

theorem mem_lat (v : Place F) (O : C3.NormalizedOrders L) (w : Place L)
    (f : Gal(L/F) → ℤ) :
    f ∈ logLat v O w ↔ ∃ u ∈ awayUnits v O, logs (F:=F) O w u = f := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,u.toMul.property,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨Additive.ofMul (⟨u,hu⟩ : awayUnits v O), rfl⟩

theorem lat_multiple (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) L]
    [FunctionField k L] (v : Place F) (O : C3.NormalizedOrders L) (w : Place L)
    (hw : covers v w) (hinj : Function.Injective (movePlace (F:=F) w))
    (a b : Gal(L/F)) : ∃ n : ℕ, 0 < n ∧ n • (Pi.single a (1:ℤ) - Pi.single b 1) ∈ logLat v O w := by
  obtain ⟨n,hn,u,hu⟩ := difference_unit k O (movePlace w a) (movePlace w b)
    ((move_degree k w a).trans (move_degree k w b).symm)
  refine ⟨n,hn,(mem_lat _ _ _ _).mpr ⟨u, ?_,?_⟩⟩
  · intro s hs t ht
    have ne (g : Gal(L/F)) : t ≠ movePlace w g :=
      fun h => hs (below_unique ht (h.symm ▸ move_covers hw g))
    change (O.ord t (Units.map (embedLocal t).toMonoidHom u)).toAdd = 0
    rw [hu,ite_eq_right (ne a),ite_eq_right (ne b),sub_self]
  · funext g
    rw [logs,← move_order]
    change (O.ord _ _).toAdd = _
    rw [hu]
    simp [hinj.eq_iff,Pi.single_apply,mul_sub]

variable [FiniteDimensional F L] [IsGalois F L]

def normU (F : Type) [Field F] {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] :
    Lˣ →* Fˣ := Units.map (Algebra.norm F)

theorem norm_product (O : C3.NormalizedOrders L) (w : Place L) (x : Lˣ) :
    ν O w (upU F L (normU F x)) = ∑ g : Gal(L/F), logs O w x g := by
  have he : upU F L (normU F x) = ∏ g : Gal(L/F), actU g x := by
    apply Units.ext
    rw [Units.coe_prod]
    exact Algebra.norm_eq_prod_automorphisms F x.val
  rw [he,ν,map_prod]
  rfl

def NoRam (o : C3.NormalizedOrders F) (O : C3.NormalizedOrders L) : Prop :=
  ∀ v : Place F, ∀ w : Place L, covers v w → ∀ x : Fˣ, ν o v x = ν O w (upU F L x)

def Everywhere (F L : Type) [Field F] [Field L] [Algebra F L] : Prop :=
  ∀ s : Place F, ∃ t : Place L, covers s t

theorem norm_constant (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F]
    [FunctionField k F] (v : Place F) (o : C3.NormalizedOrders F) (O : C3.NormalizedOrders L)
    (ex : Everywhere F L) (ram : NoRam o O) {x : Lˣ} (hx : x ∈ awayUnits v O) :
    ∀ s : Place F, ν o s (normU F x) = 0 := by
  have away (s : Place F) (hs : s ≠ v) : ν o s (normU F x) = 0 := by
    obtain ⟨t,ht⟩ := ex s
    rw [ram s t ht,norm_product]
    exact Finset.sum_eq_zero fun g _ => away_act hx g s hs t ht
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro s
  by_cases h : s = v
  · subst s
    have hp := GRPeriods.principal_product k o (normU F x)
    change ∑ᶠ t : Place F, (C3.placeDegree k t : ℤ) * ν o t (normU F x) = 0 at hp
    rw [finsum_eq_single _ v (fun t ht => by rw [away t ht,mul_zero])] at hp
    have hd : 0 < C3.placeDegree k v := by
      rw [GRPeriods.degree_at_place]
      let w := GRPeriods.placeIso k v
      let _ : Finite w.ResidueField := C3.FrobWork.residue_finite F k v
      exact Module.finrank_pos (R:=k) (M:=w.ResidueField)
    exact (mul_eq_zero.mp hp).resolve_left (by positivity)
  · exact away s h

theorem lat_witness [IsCyclic Gal(L/F)] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) L] [FunctionField k L]
    (v : Place F) (o : C3.NormalizedOrders F) (O : C3.NormalizedOrders L)
    (ex : Everywhere F L) (ram : NoRam o O) (w : Place L) (hw : covers v w)
    (hinj : Function.Injective (movePlace (F:=F) w))
    (σ : Gal(L/F)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    ∃ u : Gal(L/F) → Lˣ, (∀ g, u g ∈ awayUnits v O) ∧
      ∀ g h, ∀ z ∈ awayUnits v O,
        logs (F:=F) O w (u g / u h) = logs (F:=F) O w (actU σ z / z) → g = h := by
  have hs (f) (hf : f ∈ logLat v O w) : ∑ g, f g = 0 := by
    obtain ⟨u,hu,rfl⟩ := (mem_lat _ _ _ _).mp hf
    rw [← norm_product,← ram v w hw,norm_constant k v o O ex ram hu]
  have hc (f) (hf : f ∈ logLat v O w) : (fun g => f (σ*g)) ∈ logLat v O w := by
    obtain ⟨u,hu,rfl⟩ := (mem_lat _ _ _ _).mp hf
    exact (mem_lat _ _ _ _).mpr ⟨_,away_act hu σ,logs_shift O w σ u⟩
  obtain ⟨f,hf,h⟩ := lattice_reps σ (fun g => Subgroup.mem_zpowers_iff.mp (hσ g))
    _ hs (lat_multiple k v O w hw hinj) hc
  choose u hu he using fun g => (mem_lat _ _ _ _).mp (hf g)
  refine ⟨u,hu,fun a b z hz heq => h a b _ ((mem_lat v O w _).mpr ⟨z,hz,rfl⟩) ?_⟩
  rw [logs_div,logs_div,he,he,logs_shift] at heq
  exact heq

end
end UGI
end

section
namespace UGI
noncomputable section
open ResearchSupport.Defs.Ramanujan
open scoped Classical
variable {F L : Type} [Field F] [Field L] [Algebra F L]

def OneOrbit (F L : Type) [Field F] [Field L] [Algebra F L] : Prop :=
  ∀ (s : Place F) (w w' : Place L), covers s w → covers s w' →
    ∃ g : Gal(L/F), ∀ x : L, g x ∈ w.val ↔ x ∈ w'.val

def Representatives (v : Place F) (o : C3.NormalizedOrders F)
    (T : Finset (Place F →₀ ℤ)) : Prop :=
  ∀ D : Place F →₀ ℤ, ∃ E ∈ T, ∃ u : Fˣ, ∀ s : Place F, s ≠ v → D s = E s + ν o s u

/- Ratios of conjugates form a cocycle. A unit condition on a generator
   implies the same condition for every group element. -/
theorem away_cocycle (v : Place F) (O : C3.NormalizedOrders L) (σ : Gal(L/F))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (z : Lˣ) (hz : actU σ z / z ∈ awayUnits v O) :
    ∀ g : Gal(L/F), actU g z / z ∈ awayUnits v O := by
  let U := awayUnits v O
  let H : Subgroup Gal(L/F) :=
    { carrier := {g | actU g z / z ∈ U}
      one_mem' := by
        change actU (1 : Gal(L/F)) z / z ∈ U
        rw [show actU (1 : Gal(L/F)) z = z by exact Units.ext rfl,div_eq_mul_inv,mul_inv_cancel]
        exact U.one_mem
      mul_mem' := by
        intro g h hg hh
        change actU (g*h) z / z ∈ U
        have he : actU (g*h) z / z = actU g (actU h z / z) * (actU g z / z) := by
          rw [map_div,actU_mul]
          simp only [div_eq_mul_inv,mul_assoc,inv_mul_cancel_left]
        rw [he]
        exact U.mul_mem (away_act (show actU h z / z ∈ awayUnits v O from hh) g) hg
      inv_mem' := by
        intro g hg
        change actU g⁻¹ z / z ∈ U
        have he : actU g⁻¹ z / z = (actU g⁻¹ (actU g z / z))⁻¹ := by
          rw [map_div,actU_mul,inv_mul_cancel,
            show actU (1 : Gal(L/F)) z = z by exact Units.ext rfl,inv_div]
        rw [he]
        exact U.inv_mem (away_act (show actU g z / z ∈ awayUnits v O from hg) g⁻¹) }
  exact fun g => Subgroup.zpowers_le.mpr (show σ ∈ H from hz) (hσ g)

theorem descend (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) L]
    [FunctionField k L] (v : Place F) (O : C3.NormalizedOrders L)
    (ex : Everywhere F L) (orb : OneOrbit F L)
    (z : Lˣ) (hz : ∀ g : Gal(L/F), actU g z / z ∈ awayUnits v O) :
    ∃ D : Place F →₀ ℤ, ∀ s : Place F, s ≠ v → ∀ t : Place L, covers s t → ν O t z = D s := by
  choose a ha using (show ∀ s : Place F, ∃ t : Place L, covers s t from ex)
  have hinj : Function.Injective a := fun s r e => below_unique (ha s) (e.symm ▸ ha r)
  let f := fun s => ν O (a s) z
  have hs : (Function.support f).Finite := (finite_support k O z).preimage hinj.injOn
  refine ⟨Finsupp.ofSupportFinite f hs,fun s h t ht => ?_⟩
  obtain ⟨g,hg⟩ := orb s (a s) t (ha s) ht
  have he : movePlace (a s) g = t := Subtype.ext (by ext x; exact hg x)
  have eq := hz g s h (a s) (ha s)
  rw [ν_div,← move_order,he,sub_eq_zero] at eq
  exact eq

variable [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)]

theorem norm_one_ratio (σ : Gal(L/F)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (x : Lˣ) (hx : normU F x = 1) : ∃ z : Lˣ, actU σ z / z = x := by
  have hn : Algebra.norm F x.val = 1 := congrArg Units.val hx
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hn
  refine ⟨y⁻¹,?_⟩
  rw [map_inv,inv_div_inv]
  apply Units.ext
  rw [Units.val_div_eq_div_val]
  exact hy

theorem reduce_unit (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) L]
    [FunctionField k L] (v : Place F) (o : C3.NormalizedOrders F) (O : C3.NormalizedOrders L)
    (ex : Everywhere F L) (ram : NoRam o O) (orb : OneOrbit F L)
    (T : Finset (Place F →₀ ℤ)) (rep : Representatives v o T)
    (σ : Gal(L/F)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (x : Lˣ) (hx : x ∈ awayUnits v O) (hn : normU F x = 1) :
    ∃ E ∈ T, ∃ z : Lˣ, actU σ z / z = x ∧
      ∀ s : Place F, s ≠ v → ∀ t : Place L, covers s t → ν O t z = E s := by
  obtain ⟨z,hz⟩ := norm_one_ratio σ hσ x hn
  obtain ⟨D,hD⟩ := descend k v O ex orb z (away_cocycle v O σ hσ z (hz.symm ▸ hx))
  obtain ⟨E,hE,u,hu⟩ := rep D
  refine ⟨E,hE,z / upU F L u,?_,?_⟩
  · rw [map_div,actU_up,div_div_div_cancel_right,hz]
  · intro s hs t ht
    rw [ν_div,← ram s t ht,hD s hs t ht,hu s hs,add_sub_cancel_right]

/- A cyclic unramified extension split at v has uniformly bounded degree.
   A class of S-units modulo differences determines a norm in the constant
   field and an affine divisor class of F, by Hilbert 90 and descent. -/
theorem cyclic_bound (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) L] [FunctionField k L]
    (v : Place F) (o : C3.NormalizedOrders F) (O : C3.NormalizedOrders L)
    (ex : Everywhere F L) (ram : NoRam o O) (orb : OneOrbit F L)
    (w : Place L) (hw : covers v w) (hinj : Function.Injective (movePlace (F:=F) w))
    (T : Finset (Place F →₀ ℤ)) (rep : Representatives v o T) :
    Nat.card Gal(L/F) ≤ Nat.card ({x : Fˣ | ∀ s, ν o s x = 0} × T) := by
  let C := {x : Fˣ | ∀ s, ν o s x = 0}
  have hfin : C.Finite := global_constants k o
  let _ : Finite C := hfin.to_subtype
  obtain ⟨σ,hσ⟩ := IsCyclic.exists_generator (α:=Gal(L/F))
  obtain ⟨u,hu,hsep⟩ := lat_witness k v o O ex ram w hw hinj σ hσ
  let N : Gal(L/F) → C := fun g => ⟨normU F (u g),norm_constant k v o O ex ram (hu g)⟩
  let r : C → Gal(L/F) := Function.invFun N
  have same (g : Gal(L/F)) : normU F (u g / u (r (N g))) = 1 := by
    rw [map_div,div_eq_one]
    have h : N (r (N g)) = N g := Function.invFun_eq ⟨g,rfl⟩
    exact congrArg Subtype.val h.symm
  choose E hE z hz hν using fun g => reduce_unit k v o O ex ram orb T rep σ hσ
    (u g / u (r (N g))) ((awayUnits v O).div_mem (hu g) (hu _)) (same g)
  let f : Gal(L/F) → C × T := fun g => (N g,⟨E g,hE g⟩)
  apply Nat.card_le_card_of_injective f
  intro g h eq
  have hn : N g = N h := congrArg Prod.fst eq
  have he : E g = E h := congrArg (fun p : C × T => p.2.val) eq
  have haway : z g / z h ∈ awayUnits v O := by
    intro s hs t ht
    rw [ν_div,hν g s hs t ht,hν h s hs t ht,he,sub_self]
  refine hsep g h _ haway ?_
  have hrel : actU σ (z g / z h) / (z g / z h) = u g / u h := by
    rw [map_div,div_div_div_comm,hz,hz,hn,div_div_div_cancel_right]
  rw [hrel]

end
end UGI
end

section
namespace UGI
noncomputable section
open IntermediateField ResearchSupport.Defs.Ramanujan

variable {F : Type} [Field F]

theorem sepRestriction (F : Type) [Field F] :
    Function.Bijective (AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F)
      (separableClosure F (AlgebraicClosure F))) := by
  let S := separableClosure F (AlgebraicClosure F)
  refine ⟨?_,AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)⟩
  intro f g h
  apply AlgEquiv.ext
  intro x
  obtain ⟨p,hp⟩ := ExpChar.exists S
  have hp' : ExpChar (AlgebraicClosure F) p :=
    expChar_of_injective_algebraMap (algebraMap S (AlgebraicClosure F)).injective p
  obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem S p x
  apply iterateFrobenius_inj (AlgebraicClosure F) p n
  rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← map_pow,← hy]
  exact (f.restrictNormal_commutes S y).symm.trans
    ((congrArg (fun σ : Gal(S/F) => algebraMap S (AlgebraicClosure F) (σ y)) h).trans
      (g.restrictNormal_commutes S y))

theorem realize_galois {L : Type} [Field L] [Algebra F L] [IsGalois F L]
    (χ : Gal(L/F) →* ℂˣ) (hc : Continuous χ) (hf : (Set.range χ).Finite) :
    ∃ E : IntermediateField F L, ∃ (_ : FiniteDimensional F E) (_ : IsGalois F E)
      (_ : IsCyclic Gal(E/F)), ∀ g : Gal(L/F), χ g = 1 ↔ ∀ x : E, g x.val = x.val := by
  have ho : IsOpen (χ.ker : Set Gal(L/F)) := by
    have e : (χ.ker : Set Gal(L/F)) = χ ⁻¹' ((Set.range χ \ {1})ᶜ) := by
      ext g
      simp only [Set.mem_preimage,Set.mem_compl_iff,Set.mem_sdiff,Set.mem_singleton_iff,
        SetLike.mem_coe,MonoidHom.mem_ker,Set.mem_range_self,true_and,not_not]
    rw [e]
    exact (show (Set.range χ \ {1}).Finite from hf.sdiff).isClosed.isOpen_compl.preimage hc
  let N : ClosedSubgroup Gal(L/F) := ⟨χ.ker,χ.ker.isClosed_of_isOpen ho⟩
  let E := fixedField χ.ker
  have he : E.fixingSubgroup = χ.ker := InfiniteGalois.fixingSubgroup_fixedField N
  have hfin : FiniteDimensional F E := by
    apply (InfiniteGalois.isOpen_iff_finite E).mp
    rw [he]
    exact ho
  have hgal : IsGalois F E := by
    apply (InfiniteGalois.normal_iff_isGalois E).mp
    rw [he]
    infer_instance
  let _ : Finite χ.range := hf.to_subtype
  let _ : IsCyclic (Gal(L/F) ⧸ χ.ker) :=
    (QuotientGroup.quotientKerEquivRange χ).isCyclic.mpr inferInstance
  have hcy : IsCyclic Gal(E/F) := (InfiniteGalois.normalAutEquivQuotient N).isCyclic.mp
    (show IsCyclic (Gal(L/F) ⧸ χ.ker) from inferInstance)
  refine ⟨E,hfin,hgal,hcy,fun g => ?_⟩
  rw [← MonoidHom.mem_ker,← he,IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x => h _ x.property,fun h x hx => h ⟨x,hx⟩⟩

theorem realize (χ : Field.absoluteGaloisGroup F →ₜ* ℂˣ) (h : (Set.range χ).Finite) :
    ∃ L : IntermediateField F (AlgebraicClosure F), ∃ (_ : FiniteDimensional F L)
      (_ : IsGalois F L) (_ : IsCyclic Gal(L/F)),
      ∀ g : Field.absoluteGaloisGroup F, χ g = 1 ↔
        ∀ x : L, (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) x.val = x.val := by
  let S := separableClosure F (AlgebraicClosure F)
  let e : Gal(AlgebraicClosure F/F) ≃* Gal(S/F) :=
    MulEquiv.ofBijective (AlgEquiv.restrictNormalHom S) (sepRestriction F)
  let _ := C3.FrobWork.compact_aut F
  have he : Continuous e := InfiniteGalois.restrictNormalHom_continuous S
  let σ : Gal(AlgebraicClosure F/F) ≃ₜ Gal(S/F) :=
    Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) he
  let f : Gal(AlgebraicClosure F/F) →* ℂˣ := χ.toMonoidHom
  let ψ := f.comp e.symm.toMonoidHom
  have hc : Continuous ψ := (show Continuous f from χ.continuous).comp σ.symm.continuous
  have hf : (Set.range ψ).Finite := h.subset (by
    rintro _ ⟨x,rfl⟩
    exact ⟨e.symm x,rfl⟩)
  obtain ⟨E,hfd,hg,hcy,hker⟩ := realize_galois ψ hc hf
  let L := IntermediateField.lift E
  let a : E ≃ₐ[F] L := IntermediateField.liftAlgEquiv E
  have hfd' : FiniteDimensional F L := Module.Finite.equiv a.toLinearEquiv
  have hg' : IsGalois F L := IsGalois.of_algEquiv a
  have hcy' : IsCyclic Gal(L/F) := a.autCongr.isCyclic.mp hcy
  refine ⟨L,hfd',hg',hcy',fun g => ?_⟩
  let z : Gal(AlgebraicClosure F/F) := g
  have hχ : χ g = ψ (e z) := by
    change f z = f (e.symm (e z))
    rw [e.symm_apply_apply]
  rw [hχ,hker]
  constructor
  · intro hfix x
    obtain ⟨y,rfl⟩ := a.surjective x
    change z y.val.val = y.val.val
    exact (AlgEquiv.restrictNormalHom_apply S z y.val).symm.trans (congrArg Subtype.val (hfix y))
  · intro hfix y
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply S z y.val).trans (hfix (a y))

end
end UGI
end

section
/-! Valuation rings over a DVR. The fraction argument follows the verified
affineValuationClassification, applied here to the integral closure. -/
namespace UGI
open ResearchSupport.Defs.Ramanujan IsDedekindDomain
open IsLocalRing
noncomputable section

variable {F E : Type} [Field F] [Field E] [Algebra F E] {v : Place F}

abbrev Loc (v : Place F) (E : Type) [Field E] [Algebra F E] := integralClosure v.val E

def Extends (v : Place F) (W : ValuationSubring E) : Prop :=
  ∀ x : F, algebraMap F E x ∈ W ↔ x ∈ v.val

variable {W : ValuationSubring E}

theorem inv_unit {x : W} (hx : x.val ≠ 0) : IsUnit x ↔ x.val⁻¹ ∈ W := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h.exists_right_inv
    have eq : x.val * a.val = 1 := congrArg W.subtype ha
    rw [inv_eq_of_mul_eq_one_right eq]
    exact a.property
  exact fun h => ⟨⟨x,⟨_,h⟩,Subtype.ext (mul_inv_cancel₀ hx),Subtype.ext (inv_mul_cancel₀ hx)⟩,rfl⟩

theorem Extends.proper (hw : Extends v W) : W ≠ ⊤ := by
  let _ : IsDiscreteValuationRing v.val := v.property
  intro h
  apply properDVR v.val
  exact top_unique fun x _ => (hw x).mp (h.symm ▸ ValuationSubring.mem_top _)

theorem Extends.mem (hw : Extends v W) (x : Loc v E) : x.val ∈ W := by
  let j : v.val →+* W := (algebraMap v.val E).codRestrict W.toSubring
    (fun a => (hw a.val).mpr a.property)
  let _ : Algebra v.val W := j.toAlgebra
  let _ : IsScalarTower v.val W E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : IsIntegral v.val x.val := x.property
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (h.tower_top (A:=W))
  exact hy ▸ y.property

def Extends.hom (hw : Extends v W) : Loc v E →+* W :=
  (algebraMap (Loc v E) E).codRestrict W.toSubring hw.mem

def Extends.center (hw : Extends v W) : Ideal (Loc v E) :=
  Ideal.comap hw.hom (maximalIdeal W)

theorem Extends.prime (hw : Extends v W) : hw.center.IsPrime := by
  unfold center
  infer_instance

theorem Extends.unit_iff (hw : Extends v W) (x : Loc v E) :
    x ∉ hw.center ↔ IsUnit (hw.hom x) := by
  change hw.hom x ∉ maximalIdeal W ↔ _
  simp

theorem Extends.over (hw : Extends v W) : hw.center.LiesOver (maximalIdeal v.val) := by
  constructor
  ext x
  rw [Ideal.mem_under]
  apply not_iff_not.mp
  rw [hw.unit_iff]
  have hx : x ∉ maximalIdeal v.val ↔ IsUnit x := by simp
  rw [hx]
  by_cases h0 : x.val = 0
  · have h : x = 0 := Subtype.ext h0
    simp [h]
  have hn : (hw.hom (algebraMap v.val (Loc v E) x)).val ≠ 0 :=
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h0
  rw [inv_unit h0,inv_unit hn]
  change x.val⁻¹ ∈ v.val ↔ (algebraMap F E x.val)⁻¹ ∈ W
  rw [←map_inv₀,hw]

theorem Extends.center_ne (hw : Extends v W) : hw.center ≠ ⊥ := by
  let _ : IsDiscreteValuationRing v.val := v.property
  let _ := hw.over
  have h : maximalIdeal v.val ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  intro hbot
  apply h
  apply bot_unique
  intro x hx
  have hy : x ∈ hw.center.under v.val := hw.over.over ▸ hx
  rw [Ideal.mem_under,hbot,Ideal.mem_bot] at hy
  have hz : algebraMap F E x.val = 0 := congrArg Subtype.val hy
  exact Ideal.mem_bot.mpr (Subtype.ext ((map_eq_zero_iff _ (algebraMap F E).injective).mp hz))

variable [FiniteDimensional F E] [IsGalois F E]

omit [FiniteDimensional F E] [IsGalois F E] in
theorem Extends.to_height (hw : Extends v W)
    [IsDedekindDomain (Loc v E)] [IsFractionRing (Loc v E) E] :
    (HeightOneSpectrum.valuation E (⟨hw.center,hw.prime,hw.center_ne⟩ :
      HeightOneSpectrum (Loc v E))).valuationSubring = W := by
  let P : HeightOneSpectrum (Loc v E) := ⟨hw.center,hw.prime,hw.center_ne⟩
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hw.proper
  intro x hx
  obtain ⟨b,d,he⟩ := P.exists_primeCompl_mul_eq_of_integer x hx
  have hu := (hw.unit_iff d.val).mp d.property
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  have hd : d.val.val * u.val = 1 := congrArg W.subtype hu
  have hxe : x * d.val.val = b.val := he
  rw [show x = b.val * u.val by rw [←hxe,mul_assoc,hd,mul_one]]
  exact W.mul_mem _ _ (hw.mem b) u.property

theorem Extends.dvr (hw : Extends v W) : IsDiscreteValuationRing W := by
  let _ : IsDiscreteValuationRing v.val := v.property
  let _ : IsDedekindDomain (Loc v E) := IsIntegralClosure.isDedekindDomain v.val F E _
  let _ : IsFractionRing (Loc v E) E := IsIntegralClosure.isFractionRing_of_finite_extension v.val F E _
  rw [←hw.to_height]
  infer_instance

theorem Extends.fraction (hw : Extends v W) {x : E} (hx : x ∈ W) :
    ∃ b d : Loc v E, d ∉ hw.center ∧ x * d.val = b.val := by
  let _ : IsDiscreteValuationRing v.val := v.property
  let _ : IsDedekindDomain (Loc v E) := IsIntegralClosure.isDedekindDomain v.val F E _
  let _ : IsFractionRing (Loc v E) E := IsIntegralClosure.isFractionRing_of_finite_extension v.val F E _
  let P : HeightOneSpectrum (Loc v E) := ⟨hw.center,hw.prime,hw.center_ne⟩
  rw [←hw.to_height] at hx
  obtain ⟨b,d,he⟩ := P.exists_primeCompl_mul_eq_of_integer x hx
  exact ⟨b,d.val,d.property,he⟩

end
end UGI
end

section
namespace UGI
open ResearchSupport.Defs.Ramanujan IsDedekindDomain IsLocalRing
noncomputable section

variable {F : Type} [Field F]

theorem transport_mem {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] (v : Place F) (w w' : Place E)
    (hw : Extends v w.val) (hw' : Extends v w'.val) (σ : E ≃ₐ[F] E)
    (he : hw.center.comap (galRestrict v.val F E (Loc v E) σ) = hw'.center) :
    ∀ x : E, σ x ∈ w.val ↔ x ∈ w'.val := by
  let S := w.val.comap σ.toRingHom
  have hs : Extends v S := by
    intro x
    change σ (algebraMap F E x) ∈ w.val ↔ _
    rw [σ.commutes,hw]
  let _ : IsDiscreteValuationRing w'.val := w'.property
  have eq : w'.val = S := by
    refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hs.proper
    intro x hx
    obtain ⟨b,d,hd,heq⟩ := hw'.fraction hx
    let τ := galRestrict v.val F E (Loc v E) σ
    have hτ (b : Loc v E) : (τ b).val = σ b.val := algebraMap_galRestrict_apply v.val σ b
    have hu : IsUnit (hw.hom (τ d)) := by
      rw [←hw.unit_iff]
      rw [←he] at hd
      exact hd
    obtain ⟨y,hy⟩ := hu.exists_right_inv
    have he' : σ d.val * y.val = 1 := by
      rw [←hτ]
      exact congrArg w.val.subtype hy
    have hσ : σ x = (τ b).val * y.val := by
      rw [hτ,←heq,map_mul,mul_assoc,he',mul_one]
    change σ x ∈ w.val
    rw [hσ]
    exact w.val.mul_mem _ _ (hw.mem _) y.property
  exact fun x => SetLike.ext_iff.mp eq.symm x

theorem transitive (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (v : Place F) (w w' : Place E) (hw : covers v w) (hw' : covers v w') :
    ∃ σ : E ≃ₐ[F] E, ∀ x : E, σ x ∈ w.val ↔ x ∈ w'.val := by
  let _ : IsDiscreteValuationRing v.val := v.property
  change Extends v w.val at hw
  change Extends v w'.val at hw'
  have h (V : ValuationSubring E) (hV : Extends v V) :
      hV.center ∈ (maximalIdeal v.val).primesOver (Loc v E) := ⟨hV.prime,hV.over⟩
  obtain ⟨σ,hσ⟩ := Ideal.exists_comap_galRestrict_eq v.val F E (Loc v E) (h _ hw) (h _ hw')
  exact ⟨σ,transport_mem v w w' hw hw' σ hσ⟩

variable (L : IntermediateField F (AlgebraicClosure F)) (v : Place F) (p : C3.PlaceLift v)

def ringAt : ValuationSubring L := p.A.comap (algebraMap L (AlgebraicClosure F))

theorem at_cover : Extends v (ringAt L v p) := by
  intro x
  change algebraMap L (AlgebraicClosure F) (algebraMap F L x) ∈ p.A ↔ _
  rw [← IsScalarTower.algebraMap_apply]
  exact SetLike.ext_iff.mp p.above x

variable [FiniteDimensional F L] [IsGalois F L]

def liftPlace : Place L := ⟨ringAt L v p,(at_cover L v p).dvr⟩

include p in
theorem exists_cover : ∃ w : Place L, covers v w :=
  ⟨liftPlace L v p,at_cover L v p⟩

end
end UGI
end

section
namespace UGI
noncomputable section
open ResearchSupport.Defs.Ramanujan
open Field

variable {F : Type} [Field F]

def SplitData (p : ∀ s : Place F, C3.PlaceLift s) (v : Place F) : Prop :=
  ∀ (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L],
    (∀ s : Place F, ∀ g : (p s).A.inertiaSubgroup F, ∀ x : L, g.val.val x.val = x.val) →
    (∀ x : L, (p v).frob.val x.val = x.val) →
    (∀ (o : C3.NormalizedOrders F) (O : C3.NormalizedOrders L), NoRam o O) ∧
    (∃ w : Place L, covers v w ∧ Function.Injective (movePlace (F:=F) w))

theorem fixed_by_factorial (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L] (m : ℕ) (hm : Nat.card Gal(L/F) ≤ m)
    (g : absoluteGaloisGroup F) (x : L) :
    (show Gal(AlgebraicClosure F/F) from g ^ m.factorial) x.val = x.val := by
  let σ : Gal(AlgebraicClosure F/F) := g
  have he : (AlgEquiv.restrictNormalHom L) (σ ^ m.factorial) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans
      (Nat.dvd_factorial Nat.card_pos hm))
  change (σ ^ m.factorial) x.val = x.val
  rw [← AlgEquiv.restrictNormalHom_apply L,he]
  rfl

theorem degree_bound (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F]
    [FunctionField k F] (v : Place F) (o : C3.NormalizedOrders F)
    (T : Finset (Place F →₀ ℤ)) (rep : Representatives v o T) (L : Type) [Field L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)]
    (ex : Everywhere F L) (ram : ∀ O : C3.NormalizedOrders L, NoRam o O)
    (w : Place L) (hw : covers v w) (hinj : Function.Injective (movePlace (F:=F) w)) :
    Nat.card Gal(L/F) ≤ Nat.card ({x : Fˣ | ∀ s, ν o s x = 0} × T) := by
  obtain ⟨O⟩ := GRPeriods.orders L
  let _ : Algebra (RatFunc k) L := Algebra.compHom L (algebraMap (RatFunc k) F)
  let _ : IsScalarTower (RatFunc k) F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FunctionField k L := Module.Finite.trans F L
  exact cyclic_bound k v o O ex (ram O) (transitive L) w hw hinj T rep

/- The same exponent works for all finite characters of this form. -/
theorem uniform_power (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F]
    [FunctionField k F] (p : ∀ s : Place F, C3.PlaceLift s) (v : Place F)
    (loc : SplitData p v) :
    ∃ N : ℕ, 0 < N ∧ ∀ χ : absoluteGaloisGroup F →ₜ* ℂˣ,
      (Set.range χ).Finite → (∀ s : Place F, ∀ a : (p s).frame.degree.ker,
        χ ((p s).toGlobal a.val) = 1) → χ (p v).frob.val = 1 →
      ∀ g, χ g ^ N = 1 := by
  obtain ⟨o⟩ := GRPeriods.orders F
  obtain ⟨T,hT⟩ := affine_reps k o v
  let m := Nat.card ({x : Fˣ | ∀ s, ν o s x = 0} × T)
  refine ⟨m.factorial, Nat.factorial_pos _, fun χ hf hu hs g => ?_⟩
  obtain ⟨L,hfd,hgal,hcy,hker⟩ := realize χ hf
  have hi (s : Place F) (a : (p s).A.inertiaSubgroup F) :
      ∀ x : L, a.val.val x.val = x.val := by
    have hh : (p s).inertiaMap a ∈ (p s).deg.ker :=
      (Set.ext_iff.mp (p s).inertiaRange _).mp ⟨a,rfl⟩
    exact (hker _).mp (hu s ⟨_,hh⟩)
  obtain ⟨ram,w,hw,hinj⟩ := loc L hi ((hker _).mp hs)
  have hb : Nat.card Gal(L/F) ≤ m :=
    degree_bound k v o T hT L (fun s => exists_cover L s (p s)) (ram o) w hw hinj
  rw [← map_pow]
  exact (hker _).mpr (fixed_by_factorial L m hb g)

end
end UGI
end

section
namespace UGI
noncomputable section
open ResearchSupport.Defs.Ramanujan

theorem order_of_center (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
    {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (v : Place F) (u : Place E) (h : Extends v u.val)
    (he : h.center.ramificationIdx v.val = 1) (o : C3.NormalizedOrders E) :
    ∃ x : Fˣ, ν o u (upU F E x) = 1 := by
  let _ : Algebra k E := Algebra.compHom E (algebraMap k F)
  let _ : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsDiscreteValuationRing v.val := v.property
  let _ : IsDedekindDomain (Loc v E) := IsIntegralClosure.isDedekindDomain v.val F E _
  let V := GRPeriods.placeIso k v
  let W := GRPeriods.placeIso k u
  have hr : W.restrict F = V := by
    apply AlgebraicCurve.Place.ext
    ext x
    exact h x
  have e : W.ramificationIndex F = 1 := by
    have hp := h.prime
    have hq := h.over
    rw [AlgebraicCurve.Place.ramificationIndex_eq_ramificationIdx_fiberCenter V hr]
    change (IsLocalRing.maximalIdeal v.val).ramificationIdx' h.center = 1
    exact (Ideal.ramificationIdx'_eq_ramificationIdx _ _
      (IsDiscreteValuationRing.not_a_field v.val)).trans he
  obtain ⟨a,ha⟩ := V.exists_ord_eq_one
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [V.ord_zero] at ha
    contradiction
  let x := Units.mk0 a ha0
  refine ⟨x,?_⟩
  change (o.ord u (Units.map (embedLocal u).toMonoidHom (upU F E x))).toAdd = _
  rw [GRPeriods.on_rational k]
  change W.ord (algebraMap F E a) = 1
  rw [W.ord_restrict (F:=F),e,hr,ha,Int.natCast_one,one_mul]

theorem of_e_one (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (v : Place F) (p : C3.PlaceLift v) (he : (at_cover L v p).center.ramificationIdx v.val = 1)
    (w : Place L) (hw : covers v w) (o : C3.NormalizedOrders L) :
    ∃ x : Fˣ, (o.ord w (Units.map (embedLocal w).toMonoidHom
      (Units.map (algebraMap F L).toMonoidHom x))).toAdd = 1 := by
  let u := liftPlace L v p
  obtain ⟨x,h₁⟩ := order_of_center k v u (at_cover L v p) he o
  obtain ⟨σ,hσ⟩ := transitive L v w u hw (at_cover L v p)
  have hs : movePlace w σ = u := by
    apply Subtype.ext
    ext z
    exact hσ z
  rw [← hs,move_order,actU_up] at h₁
  exact ⟨x,h₁⟩

end
end UGI
end

section
/-!
The finite tuple argument below adapts the orbit polynomial and compactness
arguments of GeometricFrobeniusLift (Goldbach, BFvX). Here the two orbits
are computed over an intermediate field, with one translated by a prescribed
automorphism over the base field.
-/
namespace UGI
noncomputable section
open Field IsLocalRing ResearchSupport.Defs.Ramanujan.C3
open scoped Pointwise Topology

variable {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S]

private def form (v : ι → R) : MvPolynomial ι R :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

private lemma form_injective : Function.Injective (form (ι := ι) (R := R)) := by
  classical
  intro x y h
  funext i
  have he := congrArg (MvPolynomial.eval (fun j => if i = j then (1 : R) else 0)) h
  simpa [form] using he

private def orbitPoly (U : Finset (ι → R)) : Polynomial (MvPolynomial ι R) :=
  ∏ u ∈ U, (Polynomial.X - Polynomial.C (form u))

private lemma orbit_map (U : Finset (ι → R)) (f : R →+* S) :
    (orbitPoly U).map (MvPolynomial.map f) =
    ∏ u ∈ U, (Polynomial.X - Polynomial.C (form (fun i => f (u i)))) := by
  simp only [orbitPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  simp only [form, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

private lemma orbit_root [IsDomain S] (U : Finset (ι → R)) (f : R →+* S) (v : ι → S) :
    ((orbitPoly U).map (MvPolynomial.map f)).eval (form v) = 0 ↔
      ∃ u ∈ U, v = fun i => f (u i) := by
  rw [orbit_map, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
    form_injective.eq_iff]

variable {F : Type} [Field F]

private lemma tuple_finite (A : ValuationSubring (AlgebraicClosure F))
    (s : Finset A) (t : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → ↥s → A)
    (ht : ∀ σ i, (t σ i).val = σ i.val.val) :
    (Set.range t).Finite := by
  classical
  let V : ↥s → Set A := fun i =>
    A.subtype ⁻¹' (↑((minpoly F i.val.val).aroots (AlgebraicClosure F)).toFinset :
      Set (AlgebraicClosure F))
  have hV (i : ↥s) : (V i).Finite :=
    Finset.finite_toSet _ |>.preimage A.subtype_injective.injOn
  apply (Set.Finite.pi' hV).subset
  rintro _ ⟨σ,rfl⟩ i
  change (t σ i).val ∈ ((minpoly F i.val.val).aroots (AlgebraicClosure F)).toFinset
  rw [ht, Multiset.mem_toFinset, Polynomial.mem_aroots]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
  change Polynomial.aeval (σ.toAlgHom i.val.val) (minpoly F i.val.val) = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

variable (L : IntermediateField F (AlgebraicClosure F))

private lemma orbit_invariant (A : ValuationSubring (AlgebraicClosure F))
    (s : Finset A) (t : (AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F) → ↥s → A)
    (ht : ∀ σ i, (t σ i).val = σ i.val.val)
    (U : Finset (↥s → A)) (hU : ∀ u, u ∈ U ↔ ∃ σ, t σ = u)
    (σ : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F) :
    (orbitPoly U).map (MvPolynomial.map (σ.toRingHom.comp A.subtype)) =
      (orbitPoly U).map (MvPolynomial.map A.subtype) := by
  have lift (u : ↥s → A) (hu : u ∈ U) :
      ∃ v ∈ U, ∀ i, σ (u i).val = (v i).val := by
    obtain ⟨τ,rfl⟩ := (hU u).mp hu
    exact ⟨t (τ.trans σ), (hU _).mpr ⟨_,rfl⟩, fun i => by rw [ht, ht]; rfl⟩
  choose g hg eg using lift
  rw [orbit_map, orbit_map]
  refine Finset.prod_bij g hg ?_ ?_ ?_
  · intro u hu v hv h
    funext i
    apply Subtype.ext
    apply σ.injective
    rw [eg u hu, eg v hv, h]
  · intro v hv
    obtain ⟨τ,rfl⟩ := (hU v).mp hv
    let u := t (τ.trans σ.symm)
    have hu : u ∈ U := (hU _).mpr ⟨_,rfl⟩
    refine ⟨u,hu,?_⟩
    funext i
    apply Subtype.ext
    rw [← eg u hu, ht]
    simp [ht]
  · intro u hu
    have h : (fun i => (σ.toRingHom.comp A.subtype) (u i)) =
        fun i => A.subtype (g u hu i) := funext (eg u hu)
    rw [h]

private lemma orbit_translate (A : ValuationSubring (AlgebraicClosure F))
    (s : Finset A) (t t' : Gal(AlgebraicClosure F/L) → ↥s → A)
    (σ : Gal(AlgebraicClosure F/F))
    (ht' : ∀ τ i, (t' τ i).val = σ (t τ i).val)
    (U U' : Finset (↥s → A)) (hU : ∀ u, u ∈ U ↔ ∃ τ, t τ = u)
    (hU' : ∀ u, u ∈ U' ↔ ∃ τ, t' τ = u) :
    (orbitPoly U).map (MvPolynomial.map (σ.toRingHom.comp A.subtype)) =
      (orbitPoly U').map (MvPolynomial.map A.subtype) := by
  have lift (u : ↥s → A) (hu : u ∈ U) :
      ∃ v ∈ U', ∀ i, σ (u i).val = (v i).val := by
    obtain ⟨τ,rfl⟩ := (hU u).mp hu
    exact ⟨t' τ, (hU' _).mpr ⟨_,rfl⟩, fun i => (ht' τ i).symm⟩
  choose g hg eg using lift
  rw [orbit_map, orbit_map]
  refine Finset.prod_bij g hg ?_ ?_ ?_
  · intro u hu v hv h
    funext i
    apply Subtype.ext
    apply σ.injective
    rw [eg u hu, eg v hv, h]
  · intro v hv
    obtain ⟨τ,rfl⟩ := (hU' v).mp hv
    have hu : t τ ∈ U := (hU _).mpr ⟨_,rfl⟩
    refine ⟨t τ,hu,?_⟩
    funext i
    apply Subtype.ext
    rw [← eg _ hu, ht']
  · intro u hu
    have h : (fun i => (σ.toRingHom.comp A.subtype) (u i)) =
        fun i => A.subtype (g u hu i) := funext (eg u hu)
    rw [h]

def residueCompatible (A : ValuationSubring (AlgebraicClosure F)) (σ : Gal(AlgebraicClosure F/F)) :=
  ∀ x y : A, (∀ τ : Gal(AlgebraicClosure F/L), τ x.val = x.val) → y.val = σ x.val →
    residue A x = residue A y

private theorem simultaneous (A : ValuationSubring (AlgebraicClosure F))
    (σ : Gal(AlgebraicClosure F/F))
    (fix : residueCompatible L A σ)
    (s : Finset A)
    (hs : ∀ x ∈ s, ∀ τ : Gal(AlgebraicClosure F/F), τ x.val ∈ A) :
    ∃ g : Gal(AlgebraicClosure F/F), (∀ x : L, g x.val = σ x.val) ∧
      ∀ x ∈ s, ∃ y : A, y.val = g x.val ∧ residue A y = residue A x := by
  classical
  let a : Gal(AlgebraicClosure F/F) → ↥s → A := fun τ i => ⟨τ i.val.val, hs i.val i.property τ⟩
  have ha := tuple_finite A s a (fun _ _ => rfl)
  let t : Gal(AlgebraicClosure F/L) → ↥s → A := fun τ => a (τ.restrictScalars F)
  let t' : Gal(AlgebraicClosure F/L) → ↥s → A := fun τ => a ((τ.restrictScalars F).trans σ)
  have ht (τ) (i : ↥s) : (t τ i).val = τ i.val.val := rfl
  have ht' (τ) (i : ↥s) : (t' τ i).val = σ (t τ i).val := rfl
  have hf : (Set.range t).Finite := ha.subset (by rintro _ ⟨τ,rfl⟩; exact ⟨_,rfl⟩)
  have hf' : (Set.range t').Finite := ha.subset (by rintro _ ⟨τ,rfl⟩; exact ⟨_,rfl⟩)
  let U := hf.toFinset
  let U' := hf'.toFinset
  have hU (u) : u ∈ U ↔ ∃ τ, t τ = u := Set.Finite.mem_toFinset _
  have hU' (u) : u ∈ U' ↔ ∃ τ, t' τ = u := Set.Finite.mem_toFinset _
  have same : (orbitPoly U).map (MvPolynomial.map (residue A)) =
      (orbitPoly U').map (MvPolynomial.map (residue A)) := by
    ext n : 2
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    apply fix
    · intro τ
      have h := congrArg (fun P : Polynomial (MvPolynomial ↥s (AlgebraicClosure F)) =>
        (P.coeff n).coeff d) (orbit_invariant L A s t ht U hU τ)
      simp only [Polynomial.coeff_map, MvPolynomial.coeff_map] at h
      exact h
    · have h := congrArg (fun P : Polynomial (MvPolynomial ↥s (AlgebraicClosure F)) =>
        (P.coeff n).coeff d) (orbit_translate L A s t t' σ ht' U U' hU hU')
      simp only [Polynomial.coeff_map, MvPolynomial.coeff_map] at h
      exact h.symm
  let v : ↥s → ResidueField A := fun i => residue A i.val
  have root := (orbit_root U (residue A) v).mpr ⟨t 1, (hU _).mpr ⟨_,rfl⟩,rfl⟩
  rw [same] at root
  obtain ⟨u,hu,he⟩ := (orbit_root U' (residue A) v).mp root
  obtain ⟨τ,rfl⟩ := (hU' u).mp hu
  refine ⟨(τ.restrictScalars F).trans σ,fun x => congrArg σ (τ.commutes x),?_⟩
  exact fun x hx => ⟨t' τ ⟨x,hx⟩,rfl,(congrFun he ⟨x,hx⟩).symm⟩

private theorem simultaneous_all (A : ValuationSubring (AlgebraicClosure F))
    (σ₀ : Gal(AlgebraicClosure F/F))
    (fix : residueCompatible L A σ₀)
    (s : Finset A) :
    ∃ g : Gal(AlgebraicClosure F/F), (∀ x : L, g x.val = σ₀ x.val) ∧
      ∀ x ∈ s, ∃ y : A, y.val = g x.val ∧ residue A y = residue A x := by
  classical
  have frac := FrobWork.fraction_all A
  have hφ (x : A) (hx : IsUnit x) : residue A x ≠ 0 := (hx.map _).ne_zero
  choose y z hz he hy' hz' using frac
  let t := s.image y ∪ s.image z
  have ht (u : A) (hu : u ∈ t) :
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ u.val ∈ A := by
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
      exact hy' x
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
      exact hz' x
  obtain ⟨σ,hres,hσ⟩ := simultaneous L A σ₀ fix t ht
  refine ⟨σ,hres,fun x hx => ?_⟩
  obtain ⟨b,hb,rb⟩ := hσ (y x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  obtain ⟨d,hd,rd⟩ := hσ (z x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have hn : IsLocalRing.residue A d ≠ 0 := rd ▸ hφ _ (hz x)
  have hu := isUnit_of_map_unit (IsLocalRing.residue A) d (isUnit_iff_ne_zero.mpr hn)
  let a : A := b * ↑hu.unit⁻¹
  have ha : a * d = b := by
    change (b * ↑hu.unit⁻¹) * ↑hu.unit = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  refine ⟨a,?_,?_⟩
  · apply mul_right_cancel₀ (hu.map A.subtype).ne_zero
    change A.subtype a * A.subtype d = σ (A.subtype x) * A.subtype d
    rw [← map_mul, ha]
    change b.val = σ x.val * d.val
    rw [hb, hd, ← map_mul, ← he]
    rfl
  · apply mul_right_cancel₀ hn
    rw [← map_mul, ha, rb, rd, ← map_mul, he]

private theorem stable (A : ValuationSubring (AlgebraicClosure F))
    (σ : Gal(AlgebraicClosure F/F)) (q : ℕ) (hq : 0 < q)
    (hσ : ∀ x : A, ∃ y : A, y.val = σ x.val ∧ residue A y = residue A x ^ q) :
    σ ∈ A.decompositionSubgroup F := by
  have iff_mem (x : AlgebraicClosure F) : σ x ∈ A ↔ x ∈ A := by
    constructor
    · intro h
      by_contra hn
      have hx : x ≠ 0 := fun e => hn (e.symm ▸ A.zero_mem)
      let u : A := ⟨x⁻¹, (A.mem_or_inv_mem x).resolve_left hn⟩
      obtain ⟨y, hy, hr⟩ := hσ u
      have uy : IsUnit y := by
        refine isUnit_of_dvd_one ⟨⟨σ x, h⟩, Subtype.ext ?_⟩
        change (1 : AlgebraicClosure F) = y.val * σ x
        rw [hy, ← map_mul, show u.val * x = 1 from inv_mul_cancel₀ hx, map_one]
      have uu : IsUnit u := (residue_ne_zero_iff_isUnit u).mp fun e =>
        (residue_ne_zero_iff_isUnit y).mpr uy (by rw [hr, e, zero_pow hq.ne'])
      obtain ⟨w, hw⟩ := uu.exists_right_inv
      have ew : x⁻¹ * w.val = 1 := congrArg A.subtype hw
      have e : w.val = x := ((inv_mul_eq_one₀ hx).mp ew).symm
      exact hn (e ▸ w.property)
    · intro hx
      obtain ⟨y, hy, _⟩ := hσ ⟨x,hx⟩
      exact (show y.val = σ x from hy) ▸ y.property
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change σ⁻¹ x ∈ A ↔ x ∈ A
  rw [← iff_mem (σ⁻¹ x)]
  rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x]

theorem extend_inertia (A : ValuationSubring (AlgebraicClosure F))
    (σ : Gal(AlgebraicClosure F/F))
    (fix : residueCompatible L A σ) :
    ∃ g : A.inertiaSubgroup F, ∀ x : L, g.val.val x.val = σ x.val := by
  let := FrobWork.compact_aut F
  let S (x : A) : Set Gal(AlgebraicClosure F/F) :=
    {g | (∀ x : L, g x.val = σ x.val) ∧ ∃ y : A, y.val = g x.val ∧ residue A y = residue A x}
  have hc (x : A) : IsClosed (S x) := by
    apply isClosed_of_closure_subset
    intro g hg
    constructor
    · intro a
      obtain ⟨τ, ⟨hτ, _⟩, he⟩ :=
        ((mem_closure_iff_frequently.mp hg).and_eventually (FrobWork.ev_agree g a.val)).exists
      exact he.symm.trans (hτ a)
    obtain ⟨τ, ⟨_, y, hy, hφ⟩, he⟩ :=
      ((mem_closure_iff_frequently.mp hg).and_eventually (FrobWork.ev_agree g x.val)).exists
    exact ⟨y, hy.trans he, hφ⟩
  have hf (s : Finset A) : (⋂ x ∈ s, S x).Nonempty := by
    obtain ⟨g, hres, hg⟩ := simultaneous_all L A σ fix s
    exact ⟨g, Set.mem_iInter₂.mpr fun x hx => ⟨hres,hg x hx⟩⟩
  obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty hc hf
  have h (x : A) := (Set.mem_iInter.mp hg x).2
  let u : A.decompositionSubgroup F := ⟨g, stable A g 1 one_pos (by simpa using h)⟩
  refine ⟨⟨u,?_⟩,(Set.mem_iInter.mp hg 0).1⟩
  change residueAction F A u = 1
  ext x
  obtain ⟨a,rfl⟩ := residue_surjective x
  obtain ⟨y,hy,he⟩ := h a
  change residue A (u • a) = residue A a
  rw [show u • a = y from Subtype.ext hy.symm,he]

end
end UGI
end

section
namespace UGI
open Field IsLocalRing ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] (L : IntermediateField F (AlgebraicClosure F))

open Polynomial in
private theorem fixed_pow (p : ℕ) [ExpChar L p] (x : AlgebraicClosure F)
    (hx : ∀ σ : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F, σ x = x) :
    ∃ n, x ^ p ^ n ∈ (algebraMap L (AlgebraicClosure F)).range := by
  let _ : Algebra.IsAlgebraic L (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K:=F) L
  classical
  apply (minpoly.natSepDegree_eq_one_iff_pow_mem p).mp
  rw [natSepDegree_eq_of_isAlgClosed (AlgebraicClosure F), Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [Multiset.mem_toFinset, mem_aroots, Finset.mem_singleton]
  have ha : IsAlgebraic L x := Algebra.IsAlgebraic.isAlgebraic x
  constructor
  · rintro ⟨_, hy⟩
    obtain ⟨σ, e⟩ := minpoly.exists_algEquiv_of_root' ha hy
    exact e.symm.trans (hx σ)
  · rintro rfl
    exact ⟨minpoly.ne_zero ha.isIntegral, minpoly.aeval L _⟩

theorem compatible_of_mem (A : ValuationSubring (AlgebraicClosure F))
    (σ : Gal(AlgebraicClosure F/F))
    (h : ∀ x y : A, (∃ u : L, u.val = x.val) → y.val = σ x.val → residue A x = residue A y) :
    residueCompatible L A σ := by
  intro x y hx hy
  obtain ⟨q,hq⟩ := ExpChar.exists L
  obtain ⟨n,u,hu⟩ := fixed_pow L q x.val hx
  have pow := h (x ^ q ^ n) (y ^ q ^ n) ⟨u,hu⟩ (by
    change y.val ^ q ^ n = σ (x.val ^ q ^ n)
    rw [hy,map_pow])
  rw [map_pow,map_pow] at pow
  cases hq with
  | zero => simpa using pow
  | prime hp =>
    have he : ringChar (AlgebraicClosure F) = q :=
      (Algebra.ringChar_eq L _).symm.trans (ringChar.eq L q)
    let _ : Fact q.Prime := ⟨hp⟩
    let _ : CharP (ResidueField A) q := CharP.congr _
      ((C3.FrobWork.residue_characteristic A (he.symm ▸ hp)).trans he)
    apply (iterateFrobenius (ResidueField A) q n).injective
    exact pow

variable (v : Place F) (p : C3.PlaceLift v)

def inc : Loc v L →+* p.A :=
  ((algebraMap L (AlgebraicClosure F)).comp (algebraMap (Loc v L) L)).codRestrict p.A.toSubring
    (fun a => (at_cover L v p).mem a)

def res : Loc v L →+* ResidueField p.A := (residue p.A).comp (inc L v p)

theorem mem_center_iff (a : Loc v L) : a ∈ (at_cover L v p).center ↔ res L v p a = 0 := by
  apply not_iff_not.mp
  change a ∉ (at_cover L v p).center ↔ residue p.A (inc L v p a) ≠ 0
  rw [Extends.unit_iff,residue_ne_zero_iff_isUnit]
  by_cases hx : a.val = 0
  · have h : a = 0 := Subtype.ext hx
    simp [h]
  have hn : a.val.val ≠ 0 := fun h => hx (Subtype.ext h)
  rw [inv_unit (W := ringAt L v p) (x := (at_cover L v p).hom a) hx,
    inv_unit (W := p.A) (x := inc L v p a) hn]
  change algebraMap L (AlgebraicClosure F) a.val⁻¹ ∈ p.A ↔ (algebraMap L (AlgebraicClosure F) a.val)⁻¹ ∈ p.A
  rw [map_inv₀]

variable [FiniteDimensional F L] [IsGalois F L]

theorem trivial_inertia (hi : ∀ g : p.A.inertiaSubgroup F, ∀ x : L, g.val.val x.val = x.val)
    (τ : Gal(L/F)) (hτ : ∀ a : Loc v L, ∃ b : Loc v L,
      b.val = τ a.val ∧ b - a ∈ (at_cover L v p).center) :
    τ = 1 := by
  let σ := τ.liftNormal (AlgebraicClosure F)
  choose t ht hm using hτ
  have hσ (x : L) : σ x.val = (τ x).val := τ.liftNormal_commutes (AlgebraicClosure F) x
  have hinc (a : Loc v L) : (inc L v p (t a)).val = σ (inc L v p a).val := by
    change (t a).val.val = σ a.val.val
    rw [ht,hσ]
  have hres (a : Loc v L) : residue p.A (inc L v p (t a)) = residue p.A (inc L v p a) := by
    have h : res L v p (t a - a) = 0 := (mem_center_iff L v p _).mp (hm a)
    exact sub_eq_zero.mp ((RingHom.map_sub (res L v p) (t a) a).symm.trans h)
  have hc : residueCompatible L p.A σ := by
    apply compatible_of_mem
    rintro x y ⟨u,hu⟩ hy
    have hu' : u ∈ ringAt L v p := by
      change u.val ∈ p.A
      exact hu.symm ▸ x.property
    obtain ⟨b,d,hd,he⟩ := (at_cover L v p).fraction hu'
    have eqx : x * inc L v p d = inc L v p b := by
      apply Subtype.ext
      change x.val * d.val.val = b.val.val
      rw [←hu]
      exact congrArg Subtype.val he
    have eqy : y * inc L v p (t d) = inc L v p (t b) := by
      apply Subtype.ext
      change y.val * (inc L v p (t d)).val = (inc L v p (t b)).val
      rw [hy,hinc,hinc,←map_mul]
      exact congrArg σ (congrArg p.A.subtype eqx)
    have hn : residue p.A (inc L v p d) ≠ 0 := fun e => hd ((mem_center_iff L v p d).mpr e)
    apply mul_right_cancel₀ hn
    rw [←map_mul,eqx,←hres b,←eqy,map_mul,hres d]
  obtain ⟨g,hg⟩ := extend_inertia L p.A σ hc
  ext x
  exact (hσ x).symm.trans ((hg x).symm.trans (hi g x))

end
end UGI
end

section
namespace UGI
open Field IsLocalRing ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]

private theorem ram_aux (v : Place F) (W : ValuationSubring E) (hw : Extends v W)
    (hf : Finite (ResidueField v.val))
    (ht : ∀ τ : Gal(E/F), (∀ a : Loc v E, ∃ b : Loc v E,
      b.val = τ a.val ∧ b - a ∈ hw.center) → τ = 1) :
    hw.center.ramificationIdx v.val = 1 := by
  let _ : IsDiscreteValuationRing v.val := v.property
  let _ : IsDedekindDomain (Loc v E) := IsIntegralClosure.isDedekindDomain v.val F E _
  let _ : IsFractionRing (Loc v E) E := IsIntegralClosure.isFractionRing_of_finite_extension v.val F E _
  let _ : Module.Finite v.val (Loc v E) := IsIntegralClosure.finite v.val F E _
  let _ : MulSemiringAction Gal(E/F) (Loc v E) := IsIntegralClosure.MulSemiringAction v.val F E _
  let _ : IsGaloisGroup Gal(E/F) v.val (Loc v E) := IsGaloisGroup.of_isFractionRing _ _ _ F E
  let _ := hw.prime
  let _ := hw.over
  let _ : Finite (v.val ⧸ maximalIdeal v.val) := hf
  let _ : Finite (maximalIdeal v.val).ResidueField :=
    Finite.of_surjective _ (maximalIdeal v.val).bijective_algebraMap_quotient_residueField.surjective
  rw [←Ideal.ramificationIdxIn_eq_ramificationIdx (maximalIdeal v.val) hw.center Gal(E/F),
    ←Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/F)) (maximalIdeal v.val) hw.center]
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun τ => Subtype.ext (ht τ.val fun a => ?_)⟩
  exact ⟨galRestrict v.val F E (Loc v E) τ.val a,algebraMap_galRestrict_apply v.val τ.val a,
    Ideal.mem_inertia.mp τ.property a⟩

omit [FiniteDimensional F E] in
private theorem split_aux (v : Place F) (W : ValuationSubring E) (hw : Extends v W)
    (ht : ∀ τ : Gal(E/F), (∀ a : Loc v E, ∃ b : Loc v E,
      b.val = τ a.val ∧ b - a ∈ hw.center) → τ = 1)
    (hr : ∀ a : Loc v E, ∃ u : v.val, a - algebraMap v.val (Loc v E) u ∈ hw.center)
    (τ : Gal(E/F)) (hτ : ∀ x : E, τ x ∈ W ↔ x ∈ W) : τ = 1 := by
  apply ht
  intro a
  let t := galRestrict v.val F E (Loc v E) τ
  have te (x : Loc v E) : (t x).val = τ x.val := algebraMap_galRestrict_apply v.val τ x
  refine ⟨t a,te a,?_⟩
  have hs (x : Loc v E) (hx : x ∈ hw.center) : t x ∈ hw.center := by
    by_cases h0 : x.val = 0
    · rw [show x = 0 from Subtype.ext h0,map_zero]
      exact hw.center.zero_mem
    by_contra hn
    have h1 : (t x).val ≠ 0 := by rw [te]; exact (map_ne_zero_iff τ τ.injective).mpr h0
    have hu := (inv_unit (x:=hw.hom (t x)) h1).mp ((hw.unit_iff _).mp hn)
    change (t x).val⁻¹ ∈ W at hu
    rw [te,←map_inv₀,hτ] at hu
    exact ((hw.unit_iff x).mpr ((inv_unit (x:=hw.hom x) h0).mpr hu)) hx
  obtain ⟨u,hu⟩ := hr a
  have h := hs _ hu
  rw [map_sub,t.commutes] at h
  simpa only [sub_sub_sub_cancel_right] using hw.center.sub_mem h hu

variable (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (v : Place F) (p : C3.PlaceLift v)

theorem ram_one (hi : ∀ g : p.A.inertiaSubgroup F, ∀ x : L, g.val.val x.val = x.val) :
    (at_cover L v p).center.ramificationIdx v.val = 1 :=
  ram_aux _ _ (at_cover L v p) (Nat.finite_of_card_ne_zero (Nat.zero_lt_of_lt p.q_gt).ne')
    (trivial_inertia L v p hi)

open Polynomial in
private theorem residue_range {K S : Type} [Field K] [Field S] [Finite K]
    (j : K →+* S) (x : S) (h : x ^ Nat.card K = x) : ∃ y : K, j y = x := by
  let _ := Fintype.ofFinite K
  let P : K[X] := X ^ Fintype.card K - X
  have hd : P.roots.card = P.natDegree := by
    simp [P,FiniteField.roots_X_pow_card_sub_X,natDegree_X_pow_sub_X Fintype.one_lt_card]
  have hx : x ∈ (P.map j).roots := by
    rw [show P.map j = X ^ Fintype.card K - X by simp [P],
      mem_roots (X_pow_sub_X_ne_zero Fintype.one_lt_card), IsRoot.def,eval_sub,eval_pow,
      eval_X,sub_eq_zero,←Nat.card_eq_fintype_card,h]
  rw [←roots_map_of_injective_of_card_eq_natDegree j.injective hd] at hx
  obtain ⟨y,_,hy⟩ := Multiset.mem_map.mp hx
  exact ⟨y,hy⟩

omit [FiniteDimensional F L] [IsGalois F L] in
private theorem residue_base (hf : ∀ x : L, p.frob.val x.val = x.val) (a : Loc v L) :
    ∃ u : v.val, a - algebraMap v.val (Loc v L) u ∈ (at_cover L v p).center := by
  let _ : Finite (ResidueField v.val) := Nat.finite_of_card_ne_zero (Nat.zero_lt_of_lt p.q_gt).ne'
  obtain ⟨f,hf',he⟩ := C3.FrobWork.lift_residue p.above
  have hh : p.frob⁻¹ • inc L v p a = inc L v p a := by
    apply Subtype.ext
    apply p.frob.val.injective
    change p.frob.val (p.frob.val.symm a.val.val) = p.frob.val a.val.val
    rw [AlgEquiv.apply_symm_apply,hf]
  have hp : res L v p a ^ Nat.card (ResidueField v.val) = res L v p a := by
    rw [←p.geometric]
    change residue p.A (p.frob⁻¹ • inc L v p a) = residue p.A (inc L v p a)
    rw [hh]
  obtain ⟨y,hy⟩ := residue_range (ResidueField.map f) _ hp
  obtain ⟨u,rfl⟩ := residue_surjective y
  rw [ResidueField.map_residue] at hy
  have heq : inc L v p (algebraMap v.val (Loc v L) u) = f u := by
    apply Subtype.ext
    rw [he]
    rfl
  refine ⟨u,(mem_center_iff L v p _).mpr ?_⟩
  rw [RingHom.map_sub,sub_eq_zero]
  exact hy.symm.trans (congrArg (residue p.A) heq.symm)

theorem local_split (hi : ∀ g : p.A.inertiaSubgroup F, ∀ x : L, g.val.val x.val = x.val)
    (hf : ∀ x : L, p.frob.val x.val = x.val) :
    ∃ w : Place L, covers v w ∧ ∀ g : Gal(L/F), (∀ x : L, g x ∈ w.val ↔ x ∈ w.val) → g = 1 :=
  ⟨liftPlace L v p,at_cover L v p,split_aux _ _ (at_cover L v p)
    (trivial_inertia L v p hi) (residue_base L v p hf)⟩

end
end UGI
end

section
namespace UGI
open ResearchSupport.Defs.Ramanujan
theorem local_data (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
    (p : ∀ s : Place F, C3.PlaceLift s) (v : Place F) : SplitData p v := by
  intro L _ _ hi hf
  obtain ⟨w,hw,hs⟩ := local_split L v (p v) (hi v) hf
  refine ⟨?_,w,hw,move_inj hs⟩
  intro o O s t ht
  have he := ram_one L s (p s) (hi s)
  exact unram_order o O ht (of_e_one k L s (p s) he t ht O)

end UGI
end

theorem Conjectures.GeneralizedRamanujan.UnramifiedGeometricImage : (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (ℓ : ℕ) [Fact ℓ.Prime] (_h : ringChar F ≠ ℓ) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (δ : Field.absoluteGaloisGroup F →* ℂ),
    Continuous (fun g => ι.symm (δ g)) →
    (∀ v : ResearchSupport.Defs.Ramanujan.C3.Place F, ∃ p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v, ∀ a : p.frame.degree.ker, δ (p.toGlobal a.val) = 1) →
    Set.Finite (δ '' {g | ∀ (q n : ℕ) [ExpChar (AlgebraicClosure F) q], 1 < q^n →
      ∀ x : AlgebraicClosure F, x^(q^n) = x →
        (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) x = x})) := by
  classical
  intro F k _ _ _ _ _ ℓ _ _ ι δ hd hu
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v⟩ := GRSingle.Parameter.exists_place k F
  choose p hp using hu
  obtain ⟨N,hN,bound⟩ := UGI.uniform_power k p v (UGI.local_data k p v)
  exact UGI.of_uniform_power F k ℓ ι δ hd N hN p v bound hp
