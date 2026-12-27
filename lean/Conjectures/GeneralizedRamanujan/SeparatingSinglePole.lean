import Mathlib.NumberTheory.FunctionField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.Places.Basic
import Mathlib.Tactic.Linarith
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.Cohomology.Adelic.Index
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExistsRatFuncTower

/- EDGE Vol. 4, C3.  Affine coordinates with a single prescribed infinite place.
   LUOLINGc325/EDGE-Public, 9eae387a, 04-temperedness/paper.md, line 332.
   Use the NyllGeometry curve library (including its FLT-derived modules)
   to bound the genus.  No rational-place assumption is made.  Starting
   with an arbitrary function having just that pole, minimize its positive
   order.  A Frobenius root would give a smaller one.  This gives a
   separating coordinate without counting pole orders coprime to p. -/

section
open IntermediateField
namespace Pole
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

lemma initial [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FunctionField k F] : ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F := by
  let f := IsScalarTower.toAlgHom k (RatFunc k) F
  refine ⟨f RatFunc.X,
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2 RatFunc.transcendental_X, ?_⟩
  have h : f.fieldRange = k⟮f RatFunc.X⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, adjoin_map, Set.image_singleton]
  rw [← h]
  exact Module.Finite.of_equiv_equiv f.equivFieldRange.toRingEquiv (RingEquiv.refl F)
    (RingHom.ext fun _ => rfl)

lemma transfer {x : F} (ht : Transcendental k x) (hf : FiniteDimensional k⟮x⟯ F)
    (hs : Algebra.IsSeparable k⟮x⟯ F) :
    ∃ e : RatFunc k →+* F, (∀ a : k, e (RatFunc.C a) = algebraMap k F a) ∧ e RatFunc.X = x ∧
      (letI : Algebra (RatFunc k) F := e.toAlgebra
       IsScalarTower k (RatFunc k) F ∧ FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F) := by
  let u := RatFunc.algEquivOfTranscendental x ht
  let e := (algebraMap k⟮x⟯ F).comp u.toAlgHom.toRingHom
  have he (a : k) : e (RatFunc.C a) = algebraMap k F a := by
    rw [← RatFunc.algebraMap_eq_C]
    change algebraMap k⟮x⟯ F (u (algebraMap k (RatFunc k) a)) = _
    rw [u.commutes, ← IsScalarTower.algebraMap_apply]
  let : Algebra (RatFunc k) F := e.toAlgebra
  have h : RingHom.comp (algebraMap (RatFunc k) F) (u.symm.toRingEquiv : k⟮x⟯ →+* RatFunc k)
      = RingHom.comp (RingEquiv.refl F : F →+* F) (algebraMap k⟮x⟯ F) := by
    refine RingHom.ext fun a => ?_
    change algebraMap k⟮x⟯ F (u (u.symm a)) = algebraMap k⟮x⟯ F a
    rw [u.apply_symm_apply]
  exact ⟨e, he, RatFunc.algEquivOfTranscendental_X x ht,
    IsScalarTower.of_algebraMap_eq (fun a => (he a).symm),
    Module.Finite.of_equiv_equiv u.symm.toRingEquiv (RingEquiv.refl F) h,
    Algebra.IsSeparable.of_equiv_equiv u.symm.toRingEquiv (RingEquiv.refl F) h⟩

lemma const_mem [Finite k] (v : ValuationSubring F) (a : k) : algebraMap k F a ∈ v := by
  classical
  let := Fintype.ofFinite k
  rcases eq_or_ne a 0 with rfl | ha
  · simpa only [map_zero] using v.zero_mem
  rcases v.mem_or_inv_mem (algebraMap k F a) with h|h
  · exact h
  let q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  have hx : (algebraMap k F a)⁻¹ ^ (q - 1) = 1 := by
    rw [← map_inv₀, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ (inv_ne_zero ha), map_one]
  have hy : (algebraMap k F a)⁻¹ ^ (q-2) = algebraMap k F a := by
    rw [show q-1=q-2+1 by omega, pow_succ] at hx
    exact (mul_inv_eq_one₀ (by exact ((map_ne_zero (algebraMap k F)).mpr ha))).mp hx
  rw [← hy]
  exact v.pow_mem h _

lemma proper {v : ValuationSubring F} (h : IsDiscreteValuationRing v) : v ≠ ⊤ := by
  intro hv
  apply IsDiscreteValuationRing.not_isField v
  refine ⟨⟨0,1,zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  have hall (b : F) : b ∈ v := by rw [hv]; exact ValuationSubring.mem_top _
  have hmem := hall (a:F)⁻¹
  exact ⟨⟨_,hmem⟩, Subtype.ext (mul_inv_cancel₀ (fun e => ha (Subtype.ext e)))⟩
end
end Pole
end

section
namespace Pole
open IntermediateField AlgebraicCurve
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def Alone (v : Place k F) (x : F) : Prop :=
  v.ord x < 0 ∧ ∀ w : Place k F, w ≠ v → 0 ≤ w.ord x

/-- A minimal positive pole order suffices, with no restriction on the residue degree. -/
lemma choose (v : Place k F) (H : ∃ x : F, Alone v x) (p : ℕ) [hp : Fact p.Prime]
    [CharP F p] : ∃ x : F, Alone v x ∧ x ∉ (frobenius F p).fieldRange := by
  classical
  let T (m : ℕ) := ∃ x : F, Alone v x ∧ -v.ord x = (m : ℤ)
  have hT : ∃ m : ℕ, T m := by
    obtain ⟨x,hx⟩ := H
    exact ⟨(-v.ord x).toNat,x,hx,(Int.toNat_of_nonneg (neg_nonneg.mpr hx.1.le)).symm⟩
  obtain ⟨x,hx,hm⟩ := Nat.find_spec hT
  refine ⟨x,hx,?_⟩
  intro h
  obtain ⟨y,rfl⟩ := RingHom.mem_fieldRange.mp h
  have hp' : (1:ℤ) < p := by exact_mod_cast hp.out.one_lt
  have hpow (w : Place k F) : w.ord (frobenius F p y) = (p : ℤ) * w.ord y := by
    rw [frobenius_def, ← zpow_natCast]
    exact w.ord_zpow y p
  have hy : Alone v y := by
    obtain ⟨hv,hw⟩ := hx
    rw [hpow] at hv
    constructor
    · by_contra! hn
      exact (not_le.mpr hv) (mul_nonneg (by omega) hn)
    · intro w hwv
      specialize hw w hwv
      rw [hpow] at hw
      exact nonneg_of_mul_nonneg_right hw (by omega)
  have smaller := mul_lt_mul_of_neg_right hp' hy.1
  rw [hpow] at hm
  have hle := Nat.find_min' hT (m := (-v.ord y).toNat)
    ⟨y,hy,(Int.toNat_of_nonneg (neg_nonneg.mpr hy.1.le)).symm⟩
  have := hy.1
  omega

open AlgebraicCurves.FunctionFields.Proofs.Exists_separating_transcendental_of_perfectField.AlgebraicCurve.SeparatingTranscendentalOfPerfectField in
lemma separate [Finite k] {a : F} (ha : Transcendental k a)
    (hf : FiniteDimensional k⟮a⟯ F) (v : Place k F) (h : ∃ x, Alone v x) :
    ∃ x, Alone v x ∧ Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧ Algebra.IsSeparable k⟮x⟯ F := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP k p := ringChar.charP k
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨x,hx,hn⟩ := choose v h p
  have ht : Transcendental k x := transcendental_of_not_mem_fieldRange_frobenius p hn
  have hfin : FiniteDimensional k⟮x⟯ F :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental a ht
  have hdeg : Module.finrank (frobenius F p).fieldRange F = p :=
    AlgebraicCurve.finrank_frobeniusSubfield_eq_of_transcendental p a ha
  exact ⟨x,hx,ht,hfin,Algebra.IsSeparable.of_finrank_fieldRange_frobenius_eq p hdeg
    (⟨x,mem_adjoin_simple_self k x⟩ : k⟮x⟯) hn⟩

def asPlace [Finite k] (v : ValuationSubring F) (hv : IsDiscreteValuationRing v) :
    Place k F := ⟨v,const_mem v,proper hv,inferInstance⟩
end
end Pole
end

section
namespace Pole
open AlgebraicCurve

/-- Global regular functions inject into the residue field at any one place. -/
lemma finiteZero {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] (v : Place k F) : FiniteDimensional k (LSpace (0 : Divisor k F)) := by
  classical
  have : Module.Finite k v.ResidueField := IsCurveOver.finite_residueField v
  let L := LSpace (0 : Divisor k F)
  have reg (x : L) (hx : (x : F) ≠ 0) (w : Place k F) : 0 ≤ w.ord (x : F) := by
    simpa only [Finsupp.zero_apply, neg_zero] using (mem_lSpace_iff_ord.mp x.property).resolve_left hx w
  have integral (x : L) : (x : F) ∈ v.toValuationSubring := by
    by_cases h : (x : F) = 0
    · rw [h]; exact zero_mem _
    · exact v.mem_of_ord_nonneg h (reg x h v)
  let ev : L →ₗ[k] v.toValuationSubring :=
    { toFun := fun x => ⟨x.val, integral x⟩
      map_add' := by intro x y; exact Subtype.ext rfl
      map_smul' := by
        intro a x
        apply Subtype.ext
        simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def,
          MulMemClass.coe_mul, Place.coe_algebraMap] }
  let res := (Algebra.linearMap v.toValuationSubring v.ResidueField).restrictScalars k
  refine FiniteDimensional.of_injective (res.comp ev) (LinearMap.ker_eq_bot.mp ?_)
  refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
  change (Algebra.linearMap v.toValuationSubring v.ResidueField).restrictScalars k (ev x) = 0 at hx
  rw [LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
    IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff] at hx
  rcases (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos (integral x)).mp hx with h | h
  · exact Subtype.ext h
  by_cases hx0 : (x : F) = 0
  · exact Subtype.ext hx0
  obtain ⟨P, hp, hd⟩ := HasPrincipalDivisors.exists_divisor (K := k) (x : F) hx0
  have hv : 0 < P v := (hp v).symm ▸ h
  have hdv : 0 < v.deg := Module.finrank_pos
  have hpos : 0 < Divisor.degree P := by
    rw [Divisor.degree, Finsupp.liftAddHom_apply, Finsupp.sum]
    apply Finset.sum_pos'
    · intro w _
      exact mul_nonneg ((hp w).symm ▸ reg x hx0 w) (Int.natCast_nonneg _)
    · exact ⟨v, Finsupp.mem_support_iff.mpr hv.ne', mul_pos hv (Int.natCast_pos.mpr hdv)⟩
  exact (hpos.ne' hd).elim

end Pole
end

section
namespace Pole
open AlgebraicCurve

/-- The weak genus bound forces a function with exactly one prescribed pole. -/
lemma single {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveOver k F]
    (v : Place k F) (hg : StichtenothGenusExists k F) :
    ∃ x : F, Alone v x := by
  classical
  obtain ⟨_,hfin,γ,_,hγ⟩ := hg
  have : Module.Finite k v.ResidueField := IsCurveOver.finite_residueField v
  have hv : 0 < v.deg := Module.finrank_pos
  let O : Divisor k F := 0
  let m : ℤ := γ.toNat + (ell O : ℤ) + 1
  let D : Divisor k F := Finsupp.single v m
  have hm : 0 ≤ m := by unfold m; omega
  have hdeg : m ≤ Divisor.degree D := by
    rw [show D = Finsupp.single v m from rfl, Divisor.degree_single]
    exact le_mul_of_one_le_right hm (by omega)
  have hh := hγ.isMax D
  have hgt : ell O < ell D := by unfold m at hdeg; omega
  have hnot : ¬LSpace D ≤ LSpace O := fun h => hgt.not_ge (Submodule.finrank_mono h)
  obtain ⟨x,hx,hxO⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hx0 : x ≠ 0 := fun h => hxO (h ▸ (LSpace O).zero_mem)
  have outside (w : Place k F) (hw : w ≠ v) : 0 ≤ w.ord x := by
    have hw' := (mem_lSpace_iff_ord.mp hx).resolve_left hx0 w
    simpa only [D,Finsupp.single_eq_of_ne hw,neg_zero] using hw'
  refine ⟨x, ?_, outside⟩
  by_contra! h
  apply hxO
  refine mem_lSpace_iff_ord.mpr (.inr fun w => ?_)
  simp only [O,Finsupp.zero_apply,neg_zero]
  exact if hw : w = v then hw.symm ▸ h else outside w hw
end Pole
end

section
namespace Pole
open IntermediateField AlgebraicCurve

/-- Install the given extension only for reading its constants. The new extension
    is a fresh one, with no separability assumption on the original map. -/
theorem finish (produce : ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F]
    (a : F), Transcendental k a → FiniteDimensional k⟮a⟯ F →
    ∀ v : Place k F, ∃ x : F, Alone v x)
    (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F]
    (v : ValuationSubring F) (hv : IsDiscreteValuationRing v) :
    ∃ e : RatFunc k →+* F,
      (∀ a : k, e (RatFunc.C a) = algebraMap (RatFunc k) F (RatFunc.C a)) ∧
      e RatFunc.X ∉ v ∧
      (∀ w : ValuationSubring F, IsDiscreteValuationRing w → w ≠ v → e RatFunc.X ∈ w) ∧
      (letI : Algebra (RatFunc k) F := e.toAlgebra
       FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F) := by
  classical
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  have : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let P : Place k F := asPlace v hv
  obtain ⟨a,ha,hf⟩ := initial (k := k) (F := F)
  obtain ⟨x,hx,ht,hfin,hsep⟩ := separate ha hf P (produce k F a ha hf P)
  obtain ⟨e,hc,he,hrest⟩ := transfer ht hfin hsep
  refine ⟨e,hc,?_,?_,hrest.2⟩
  · rw [he]
    exact fun h => hx.1.not_ge (P.ord_nonneg_of_mem h)
  · intro w hw hwv
    rw [he]
    let Q : Place k F := asPlace w hw
    have hne : Q ≠ P := fun h => hwv (congrArg Place.toValuationSubring h)
    exact Q.mem_toValuationSubring_of_ord_nonneg (hx.2 Q hne)

end Pole
end

section
namespace Pole
open AlgebraicCurve IntermediateField

/-- First choose an auxiliary separating parameter, solely to obtain the
    weak Riemann inequality over the original finite field of constants. -/
lemma produce (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F]
    (a : F) (ha : Transcendental k a) (hf : FiniteDimensional k⟮a⟯ F)
    (v : Place k F) : ∃ x : F, Alone v x := by
  classical
  obtain ⟨t,ht,hft,hst⟩ := exists_separating_transcendental_of_perfectField ha hf
  have : IsCurveOver k F := isCurveOver_of_transcendental ht hft hst
  have : Nonempty (Place k F) := ⟨v⟩
  have : FiniteDimensional k (LSpace (0 : Divisor k F)) := finiteZero v
  obtain ⟨e,_,_,htower⟩ := transfer ht hft hst
  let : Algebra (RatFunc k) F := e.toAlgebra
  have : IsScalarTower k (RatFunc k) F := htower.1
  have : FiniteDimensional (RatFunc k) F := htower.2.1
  have : Algebra.IsSeparable (RatFunc k) F := htower.2.2
  exact single v (RationalFunctionField.stichtenothGenusExists_of_ratFunc_tower k F)

theorem solve (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F]
    [FunctionField k F] (v : ValuationSubring F) : IsDiscreteValuationRing v →
    ∃ e : RatFunc k →+* F,
      (∀ a : k, e (RatFunc.C a) = algebraMap (RatFunc k) F (RatFunc.C a)) ∧
      e RatFunc.X ∉ v ∧
      (∀ w : ValuationSubring F, IsDiscreteValuationRing w → w ≠ v → e RatFunc.X ∈ w) ∧
      (letI : Algebra (RatFunc k) F := e.toAlgebra
       FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F) :=
  finish produce k F v
end Pole
end

theorem Conjectures.GeneralizedRamanujan.SeparatingSinglePole : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (v : ValuationSubring F), IsDiscreteValuationRing v → ∃ e : RatFunc k →+* F, (∀ a : k, e (RatFunc.C a) = algebraMap (RatFunc k) F (RatFunc.C a)) ∧ e RatFunc.X ∉ v ∧ (∀ w : ValuationSubring F, IsDiscreteValuationRing w → w ≠ v → e RatFunc.X ∈ w) ∧ (letI : Algebra (RatFunc k) F := e.toAlgebra; FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F)) := by
  exact Pole.solve
