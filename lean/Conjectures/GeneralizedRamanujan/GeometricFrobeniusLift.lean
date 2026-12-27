import Mathlib
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.WDRestriction

/- SPDX-License-Identifier: Apache-2.0
Geometric Frobenius at a place of a global function field.
We work with the valuation rings and the residue action in PlaceWeil.
For compactness we restrict scalars from the relative perfect closure.
For the simultaneous lifting step we reduce a polynomial whose roots
encode an entire finite tuple of conjugates, including denominators.
-/

namespace ResearchSupport.Defs.Ramanujan.C3.FrobWork

open Polynomial IsLocalRing IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

/-- A polynomial relation over a parameter reducing to zero would yield a
relation in the residue field at the first nonzero coefficient. -/
private theorem coeff_rel {k R ι : Type} [Field k] [CommRing R] [IsDomain R]
    [IsLocalRing R] [Algebra k R] (t : R) (ht : t ≠ 0) (ht' : residue R t = 0)
    (b : ι → R) (hb : LinearIndependent k (fun i => residue R (b i))) (s : Finset ι)
    (p : ι → k[X]) (h : ∑ i ∈ s, aeval t (p i) * b i = 0) :
    ∀ i ∈ s, p i = 0 := by
  have step (q : ι → k[X]) (hq : ∑ i ∈ s, aeval t (q i) * b i = 0) :
      ∀ i ∈ s, (q i).coeff 0 = 0 := by
    apply (linearIndependent_iff'.mp hb s (fun i => (q i).coeff 0))
    have hz := congrArg (algebraMap R (ResidueField R)) hq
    simp only [map_sum, map_mul, map_zero, ← aeval_algebraMap_apply] at hz
    simp only [ResidueField.algebraMap_eq, ht', ← coeff_zero_eq_aeval_zero'] at hz
    simpa only [Algebra.smul_def] using hz
  suffices ∀ n : ℕ, ∀ q : ι → k[X], (∑ i ∈ s, aeval t (q i) * b i) = 0 →
      ∀ i ∈ s, (q i).coeff n = 0 by
    intro i hi
    ext n
    rw [this n p h i hi, coeff_zero]
  intro n
  induction n with
  | zero => exact step
  | succ n ih =>
    intro q hq i hi
    have hdiv : ∑ j ∈ s, aeval t (q j).divX * b j = 0 := by
      apply (mul_eq_zero.mp (show t * (∑ j ∈ s, aeval t (q j).divX * b j) = 0 from ?_)).resolve_left ht
      rw [Finset.mul_sum, ← hq]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := X_mul_divX_add (q j)
      rw [step q hq j hj, map_zero, add_zero] at hj'
      have he := congrArg (aeval t) hj'
      rw [map_mul, aeval_X] at he
      rw [← mul_assoc, he]
    rw [← coeff_divX]
    exact ih (fun j => (q j).divX) hdiv i hi

private theorem finite_index {k F ι : Type} [Field k] [Field F] [Algebra k F]
    (y : F) [FiniteDimensional k⟮y⟯ F] (b : ι → F)
    (hl : LinearIndependent (Algebra.adjoin k {y}) b) : Finite ι := by
  have : IsFractionRing (Algebra.adjoin k {y}) k⟮y⟯ := inferInstance
  have hb : LinearIndependent k⟮y⟯ b :=
    (LinearIndependent.iff_fractionRing (Algebra.adjoin k {y}) k⟮y⟯).mp hl
  exact hb.finite

theorem residue_finite (F k : Type) [Field F] [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : Place F) :
    Finite (IsLocalRing.ResidueField v.val) := by
  classical
  let V := v.val
  have : IsDiscreteValuationRing V := v.property
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  have : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have mem (x : k) : algebraMap k F x ∈ V := by
    by_cases hx : x = 0
    · rw [hx, map_zero]; exact zero_mem V
    apply (V.valuation_le_one_iff _).mp
    have hz := congrArg (fun y : k => V.valuation (algebraMap k F y))
      (FiniteField.pow_card_sub_one_eq_one x hx)
    simp only [map_pow, map_one] at hz
    exact ((pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)).mp hz).le
  let _ : Algebra k V := ((algebraMap k F).codRestrict V mem).toAlgebra
  have : IsScalarTower k V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hr : residue V t = 0 :=
    by_contra fun h => ht.not_isUnit ((residue_ne_zero_iff_isUnit t).mp h)
  let y : F := algebraMap V F t
  have inj : Function.Injective (algebraMap V F) := V.subtype_injective
  have hy : Transcendental k y := by
    apply transcendental_iff.mpr
    intro p hp
    have rel : ∑ _i ∈ ({()} : Finset Unit), aeval t p * (1 : V) = 0 := by
      simp only [Finset.sum_singleton, mul_one]
      apply inj
      rw [map_zero, ← aeval_algebraMap_apply]
      exact hp
    have hi : LinearIndependent k (fun _ : Unit => residue V (1 : V)) := by
      simp
    exact coeff_rel t ht.ne_zero hr (fun _ : Unit => 1) hi {()} (fun _ => p) rel () (by simp)
  have : FiniteDimensional k⟮y⟯ F := FunctionField.finiteDimensional_of_adjoin_transcendental hy
  let B := Module.Basis.ofVectorSpace k (ResidueField V)
  choose b hb using fun i => residue_surjective (B i)
  have hi : LinearIndependent k (fun i => residue V (b i)) := by
    simpa only [hb] using B.linearIndependent
  have hl : LinearIndependent (Algebra.adjoin k {y}) (fun i => algebraMap V F (b i)) := by
    rw [linearIndependent_iff']
    intro s g hg
    have rep (i) : ∃ p : k[X], aeval y p = (g i).val := by
      exact (show Algebra.adjoin k {y} ≤ (aeval y : k[X] →ₐ[k] F).range from
        (Algebra.adjoin_singleton_eq_range_aeval k y).le) (g i).property
    choose p hp using rep
    have rel : ∑ i ∈ s, aeval t (p i) * b i = 0 := by
      apply inj
      rw [map_zero, map_sum, ← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← aeval_algebraMap_apply]
      change aeval y (p i) * _ = _
      rw [hp]
      rfl
    intro i hi'
    apply Subtype.ext
    rw [← hp i, coeff_rel t ht.ne_zero hr b hi s p rel i hi', map_zero]
    rfl
  have hf := finite_index (k := k) y _ hl
  have : Module.Finite k (ResidueField V) := Module.Finite.of_basis B
  exact Module.finite_of_finite k

end ResearchSupport.Defs.Ramanujan.C3.FrobWork

namespace ResearchSupport.Defs.Ramanujan.C3.FrobWork
open Field Filter
open scoped Topology Pointwise

theorem above_exists {F : Type} [Field F] (v : Place F) :
    ∃ A : ValuationSubring (AlgebraicClosure F), Above v A := by
  let i := algebraMap F (AlgebraicClosure F)
  let f := i.comp v.val.subtype
  obtain ⟨A, h, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict A.toSubring h
  let : IsLocalHom g := hloc
  refine ⟨A, ?_⟩
  change A.comap i = v.val
  ext x
  change i x ∈ A ↔ x ∈ v.val
  refine ⟨fun hx => ?_, fun hx => h ⟨x,hx⟩⟩
  by_contra hn
  have hx0 : x ≠ 0 := fun hz => hn (hz ▸ v.val.zero_mem)
  let a : v.val := ⟨x⁻¹, (v.val.mem_or_inv_mem x).resolve_left hn⟩
  have hunit : IsUnit a := by
    apply IsUnit.of_map g
    refine isUnit_iff_exists_inv.mpr ⟨⟨i x, hx⟩, ?_⟩
    apply A.subtype_injective
    change i (x⁻¹) * i x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have hm : x⁻¹ ∉ v.val.nonunits := fun hh =>
    (mem_nonunits_iff.mp (ValuationSubring.coe_mem_nonunits_iff.mp
      (show (a : F) ∈ v.val.nonunits from hh))) hunit
  exact hm ((v.val.inv_mem_nonunits_iff).mpr (Or.inr hn))

theorem compact_aut (F : Type) [Field F] :
    CompactSpace Gal(AlgebraicClosure F/F) := by
  let L := AlgebraicClosure F
  let P := perfectClosure F L
  let : Algebra.IsAlgebraic P L := Algebra.IsAlgebraic.tower_top (K := F) P
  let : IsGalois P L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let res : Gal(L/P) →* Gal(L/F) := AlgEquiv.restrictScalarsHom F
  have surj : Function.Surjective res := by
    intro σ
    have fix : σ.toAlgHom.comp P.val = P.val := by
      apply IsPurelyInseparable.injective_restrictDomain F P F L
      exact AlgHom.ext (fun a => σ.commutes a)
    refine ⟨{ σ with commutes' := fun a => DFunLike.congr_fun fix a }, ?_⟩
    rfl
  have cont : Continuous res := by
    apply continuous_of_tendsto_nhds_one res
    rw [Tendsto]
    intro U hU
    obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff F L U).mp hU
    let b := Module.finBasis F E
    have hs : (⋂ j, (MulAction.stabilizer Gal(L/P) (b j : L) : Set Gal(L/P))) ∈ 𝓝 1 :=
      Filter.iInter_mem.mpr fun j =>
        (stabilizer_isOpen_of_isIntegral (K := P) (b j : L)).mem_nhds (Subgroup.one_mem _)
    apply Filter.mem_of_superset hs
    intro σ hσ
    apply h
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    have hlin : ((res σ).toAlgHom.comp E.val).toLinearMap = E.val.toLinearMap := by
      apply b.ext
      intro j
      exact MulAction.mem_stabilizer_iff.mp (Set.mem_iInter.mp hσ j)
    intro x hx
    exact DFunLike.congr_fun hlin ⟨x,hx⟩
  exact surj.compactSpace cont

lemma ev_agree {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsIntegral F L]
    (g : Gal(L/F)) (x : L) : ∀ᶠ h in 𝓝 g, h x = g x := by
  have he := (stabilizer_isOpen_of_isIntegral (K := F) x).preimage
    (continuous_const.mul continuous_id : Continuous fun h : Gal(L/F) => g⁻¹ * h)
  filter_upwards [he.mem_nhds (x := g) (by simp)] with h hh
  have hfix : g.symm (h x) = x := MulAction.mem_stabilizer_iff.mp hh
  exact g.symm_apply_eq.mp hfix

theorem by_compact {F : Type} [Field F] (A : ValuationSubring (AlgebraicClosure F))
    (φ : A →+* IsLocalRing.ResidueField A)
    (h : ∀ s : Finset A, ∃ σ : Gal(AlgebraicClosure F/F), ∀ x ∈ s,
      ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x) :
    ∃ σ : Gal(AlgebraicClosure F/F), ∀ x : A,
      ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x := by
  let := compact_aut F
  let S (x : A) : Set Gal(AlgebraicClosure F/F) :=
    {σ | ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x}
  have hc (x : A) : IsClosed (S x) := by
    apply isClosed_of_closure_subset
    intro g hg
    obtain ⟨σ, ⟨y, hy, hφ⟩, he⟩ :=
      ((mem_closure_iff_frequently.mp hg).and_eventually (ev_agree g x.val)).exists
    exact ⟨y, hy.trans he, hφ⟩
  have hf (s : Finset A) : (⋂ x ∈ s, S x).Nonempty := by
    obtain ⟨σ, hσ⟩ := h s
    exact ⟨σ, Set.mem_iInter₂.mpr hσ⟩
  obtain ⟨σ, hσ⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨σ, Set.mem_iInter.mp hσ⟩

theorem closed_decomp {F : Type} [Field F] (A : ValuationSubring (AlgebraicClosure F)) :
    IsClosed (A.decompositionSubgroup F : Set Gal(AlgebraicClosure F/F)) := by
  apply isClosed_of_closure_subset
  intro g hg
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  obtain ⟨h, hh, he⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually
    (continuousAt_inv.eventually (ev_agree g⁻¹ x))).exists
  change g⁻¹ x ∈ A ↔ x ∈ A
  rw [← he]
  change h⁻¹ • x ∈ A ↔ x ∈ A
  rw [← ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    MulAction.mem_stabilizer_iff.mp hh]

theorem compact_inertia {F : Type} [Field F] (A : ValuationSubring (AlgebraicClosure F)) :
    IsCompact (A.inertiaSubgroup F : Set (A.decompositionSubgroup F)) := by
  let := compact_aut F
  let : CompactSpace (A.decompositionSubgroup F) :=
    isCompact_iff_compactSpace.mp (closed_decomp A).isCompact
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  intro g hg
  change residueAction F A g = 1
  ext y
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨h, hh, he⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually
    (continuous_subtype_val.continuousAt.eventually (ev_agree g.val (x : AlgebraicClosure F)))).exists
  have hx : h • x = g • x := Subtype.ext he
  change IsLocalRing.residue A (g • x) = IsLocalRing.residue A x
  rw [← hx]
  change residueAction F A h (IsLocalRing.residue A x) = _
  rw [show residueAction F A h = 1 from hh]
  rfl

end ResearchSupport.Defs.Ramanujan.C3.FrobWork

namespace ResearchSupport.Defs.Ramanujan.C3.FrobWork
open Field IsLocalRing Polynomial
noncomputable section
variable {F : Type} [Field F] {v : Place F}

theorem fixed_pow (p : ℕ) [ExpChar F p] (x : AlgebraicClosure F)
    (hx : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ x = x) :
    ∃ n, x ^ p ^ n ∈ (algebraMap F (AlgebraicClosure F)).range := by
  classical
  apply (minpoly.natSepDegree_eq_one_iff_pow_mem p).mp
  rw [natSepDegree_eq_of_isAlgClosed (AlgebraicClosure F), Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [Multiset.mem_toFinset, mem_aroots, Finset.mem_singleton]
  have ha : IsAlgebraic F x := Algebra.IsAlgebraic.isAlgebraic x
  constructor
  · rintro ⟨_, hy⟩
    obtain ⟨σ, e⟩ := minpoly.exists_algEquiv_of_root' ha hy
    exact e.symm.trans (hx σ)
  · rintro rfl
    exact ⟨minpoly.ne_zero ha.isIntegral, minpoly.aeval F _⟩

theorem residue_characteristic {L : Type} [Field L] (B : ValuationSubring L)
    (hp : (ringChar L).Prime) : ringChar (ResidueField B) = ringChar L := by
  have hv : (↑(ringChar L) : B) = 0 := by
    apply B.subtype_injective
    rw [map_natCast, map_zero, CharP.cast_eq_zero L (ringChar L)]
  have hr := congrArg (residue B) hv
  rw [map_natCast, map_zero] at hr
  exact CharP.ringChar_of_prime_eq_zero hp hr

theorem lift_residue {A : ValuationSubring (AlgebraicClosure F)} (ha : Above v A) :
    ∃ f : v.val →+* A, IsLocalHom f ∧ ∀ x, (f x).val = algebraMap F (AlgebraicClosure F) x.val := by
  let i := algebraMap F (AlgebraicClosure F)
  have hi (x : F) : i x ∈ A ↔ x ∈ v.val := by
    change x ∈ A.comap i ↔ _
    rw [show A.comap i = v.val from ha]
  let f : v.val →+* A := (i.comp v.val.subtype).codRestrict A fun x => (hi _).mpr x.property
  refine ⟨f, ⟨?_⟩, fun _ => rfl⟩
  intro x h
  have hn : x.val ≠ 0 := fun e => h.ne_zero (by rw [show x = 0 from Subtype.ext e, map_zero])
  have hu := (A.valuation_eq_one_iff (f x)).mp h
  have hinv : x.val⁻¹ ∈ v.val := by
    rw [← hi, map_inv₀, ← A.valuation_le_one_iff, map_inv₀]
    change (A.valuation (f x).val)⁻¹ ≤ 1
    rw [hu, inv_one]
  exact isUnit_of_dvd_one ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hn).symm⟩

theorem make_phi {A : ValuationSubring (AlgebraicClosure F)}
    (ha : Above v A) (hp : (ringChar F).Prime) [Finite (ResidueField v.val)] :
    ∃ φ : A →+* ResidueField A,
      (∀ x, φ x = residue A x ^ Nat.card (ResidueField v.val)) ∧
      (∀ x : A, (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ x.val = x.val) →
        φ x = residue A x) := by
  let _ := Fintype.ofFinite (ResidueField v.val)
  let _ : Fact (ringChar F).Prime := ⟨hp⟩
  let _ : CharP (ResidueField v.val) (ringChar F) :=
    CharP.congr _ (residue_characteristic v.val hp)
  let _ : CharP (ResidueField A) (ringChar F) :=
    CharP.congr _ ((residue_characteristic A (by rw [← Algebra.ringChar_eq F _]; exact hp)).trans
      (Algebra.ringChar_eq F _).symm)
  obtain ⟨m, _, hq⟩ := FiniteField.card (ResidueField v.val) (ringChar F)
  let φ := (iterateFrobenius (ResidueField A) (ringChar F) m).comp (residue A)
  have he (x : A) : φ x = residue A x ^ Nat.card (ResidueField v.val) := by
    rw [Nat.card_eq_fintype_card, hq]
    rfl
  refine ⟨φ, he, ?_⟩
  intro x hx
  obtain ⟨n,y,hy⟩ := fixed_pow (ringChar F) x.val hx
  obtain ⟨f, hl, hf⟩ := lift_residue ha
  have hmy : y ∈ v.val := by
    rw [← show A.comap (algebraMap F (AlgebraicClosure F)) = v.val from ha,
      ValuationSubring.mem_comap, hy]
    exact pow_mem x.property _
  have hxy : f ⟨y, hmy⟩ = x ^ (ringChar F)^n := Subtype.ext ((hf _).trans hy)
  have hf' (b : v.val) : φ (f b) = residue A (f b) := by
    rw [he, ← ResidueField.map_residue, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  apply (iterateFrobenius (ResidueField A) (ringChar F) n).injective
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← hxy, hf']

end
end ResearchSupport.Defs.Ramanujan.C3.FrobWork

namespace ResearchSupport.Defs.Ramanujan.C3.FrobWork
open Field IsLocalRing Polynomial
noncomputable section
variable {F : Type} [Field F] {v : Place F}

/-- After the first zero the orbit is constantly one. -/
private def den {R : Type} [CommRing R] (x : R) : ℕ → R
  | 0 => x
  | n+1 => den x n * (den x n - 1) + 1

private lemma map_den {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (n : ℕ) : f (den x n) = den (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [den, map_add, map_mul, map_sub, map_one, ih, ← den]

private lemma den_nonzero {R : Type} [CommRing R] [Nontrivial R] (x : R) :
    ∃ m : ℕ, ∀ n ≥ m, den x n ≠ 0 := by
  by_cases h : ∃ m, den x m = 0
  · obtain ⟨m, hm⟩ := h
    refine ⟨m+1, fun n hn => ?_⟩
    have h1 : den x n = 1 := by
      induction n, hn using Nat.le_induction with
      | base => simp only [den, hm, zero_mul, zero_add]
      | succ n _ ih => simp only [den, ih, sub_self, mul_zero, zero_add]
    exact h1.symm ▸ one_ne_zero
  · exact ⟨0, fun n _ e => h ⟨n, e⟩⟩

private lemma eventual_large {L : Type} [Field L] (B : ValuationSubring L) (x : L) :
    ∃ m : ℕ, ∀ n ≥ m, max 1 (B.valuation x) ≤ B.valuation (den x n) := by
  by_cases hx : x ∈ B
  · let u : B := ⟨x,hx⟩
    obtain ⟨m, hm⟩ := den_nonzero (residue B u)
    refine ⟨m, fun n hn => ?_⟩
    have hu : IsUnit (den u n) := (residue_ne_zero_iff_isUnit _).mp (by
      rw [map_den]
      exact hm n hn)
    have h := (B.valuation_eq_one_iff _).mp hu
    change B.valuation (B.subtype (den u n)) = 1 at h
    rw [map_den] at h
    rw [max_eq_left ((B.valuation_le_one_iff x).mpr hx)]
    exact h.ge
  · have h : 1 < B.valuation x := lt_of_not_ge (mt (B.valuation_le_one_iff x).mp hx)
    refine ⟨0, fun n _ => ?_⟩
    rw [max_eq_right h.le]
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      specialize ih (Nat.zero_le n)
      have h' := h.trans_le ih
      have hv : B.valuation (den x n - 1) = B.valuation (den x n) :=
        B.valuation.map_sub_eq_of_lt_left (by rw [map_one]; exact h')
      have he : B.valuation (den x n) ≤ B.valuation (den x n * (den x n - 1)) := by
        rw [map_mul,hv]
        exact le_mul_of_one_le_right zero_le h'.le
      rw [den, B.valuation.map_add_eq_of_lt_left (by rw [map_one]; exact h'.trans_le he)]
      exact ih.trans he

/-- Both parts of the fraction are integral at all conjugates and the
denominator is a unit at the specified valuation. -/
theorem fraction_all (A : ValuationSubring (AlgebraicClosure F)) (x : A) :
    ∃ y z : A, IsUnit z ∧ x * z = y ∧
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ y.val ∈ A) ∧
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ z.val ∈ A) := by
  classical
  choose m hm using eventual_large A
  let S := ((minpoly F x.val).aroots (AlgebraicClosure F)).toFinset
  let n := S.sup m
  have hs (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : σ x.val ∈ S := by
    unfold S
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    change aeval (σ.toAlgHom x.val) (minpoly F x.val) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hv (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      max 1 (A.valuation (σ x.val)) ≤ A.valuation (σ (den x.val n)) := by
    change _ ≤ A.valuation (σ.toRingHom _)
    rw [map_den]
    exact hm (σ x.val) n (Finset.le_sup (f := m) (hs σ))
  have hd : IsUnit (den x n) := by
    rw [A.valuation_eq_one_iff]
    refine le_antisymm ((A.valuation_le_one_iff _).mpr (den x n).property) ?_
    change 1 ≤ A.valuation (A.subtype (den x n))
    rw [map_den]
    exact (le_max_left _ _).trans (hv (AlgEquiv.refl))
  obtain ⟨z, hz⟩ := hd.exists_right_inv
  have eq (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      A.valuation (σ (den x.val n)) * A.valuation (σ z.val) = 1 := by
    have e := congrArg A.subtype hz
    rw [map_mul, map_den, map_one] at e
    rw [← map_mul, ← map_mul, show den x.val n * z.val = 1 from e, map_one, map_one]
  refine ⟨x*z, z, isUnit_of_dvd_one ⟨den x n, hz.symm.trans (mul_comm _ _)⟩, rfl, ?_, ?_⟩
  · intro σ
    rw [← A.valuation_le_one_iff]
    change A.valuation (σ (x.val * z.val)) ≤ 1
    rw [map_mul, map_mul]
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hv σ)) zero_le).trans_eq (eq σ)
  · intro σ
    rw [← A.valuation_le_one_iff]
    have h := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (hv σ)) (show 0 ≤ A.valuation (σ z.val) from zero_le)
    rw [one_mul] at h
    exact h.trans_eq (eq σ)

end
end ResearchSupport.Defs.Ramanujan.C3.FrobWork

namespace ResearchSupport.Defs.Ramanujan.C3.FrobWork
noncomputable section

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

private lemma orbit_invariant (A : ValuationSubring (AlgebraicClosure F))
    (s : Finset A) (t : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → ↥s → A)
    (ht : ∀ σ i, (t σ i).val = σ i.val.val)
    (U : Finset (↥s → A)) (hU : ∀ u, u ∈ U ↔ ∃ σ, t σ = u)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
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

theorem simultaneous (A : ValuationSubring (AlgebraicClosure F))
    (φ : A →+* IsLocalRing.ResidueField A)
    (fix : ∀ x : A, (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ x.val = x.val) → φ x = IsLocalRing.residue A x)
    (s : Finset A)
    (hs : ∀ x ∈ s, ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ x.val ∈ A) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ x ∈ s, ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x := by
  classical
  let t : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → ↥s → A :=
    fun σ i => ⟨σ i.val.val, hs i.val i.property σ⟩
  have ht (σ) (i : ↥s) : (t σ i).val = σ i.val.val := rfl
  let U := (tuple_finite A s t ht).toFinset
  have hU (u) : u ∈ U ↔ ∃ σ, t σ = u := Set.Finite.mem_toFinset _
  have same : (orbitPoly U).map (MvPolynomial.map φ) =
      (orbitPoly U).map (MvPolynomial.map (IsLocalRing.residue A)) := by
    ext n : 2
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    apply fix
    intro σ
    have h := congrArg (fun P : Polynomial (MvPolynomial ↥s (AlgebraicClosure F)) =>
      (P.coeff n).coeff d) (orbit_invariant A s t ht U hU σ)
    simp only [Polynomial.coeff_map, MvPolynomial.coeff_map] at h
    exact h
  let v : ↥s → IsLocalRing.ResidueField A := fun i => φ i.val
  have root := (orbit_root U φ v).mpr
    ⟨t 1, (hU _).mpr ⟨_,rfl⟩,rfl⟩
  rw [same] at root
  obtain ⟨u,hu,he⟩ := (orbit_root U (IsLocalRing.residue A) v).mp root
  obtain ⟨σ,rfl⟩ := (hU u).mp hu
  exact ⟨σ,fun x hx => ⟨t σ ⟨x,hx⟩,rfl,(congrFun he ⟨x,hx⟩).symm⟩⟩

/-- Pass from elements whose conjugates remain integral to fractions
    whose denominators are units at the chosen place. -/
theorem simultaneous_all (A : ValuationSubring (AlgebraicClosure F))
    (φ : A →+* IsLocalRing.ResidueField A)
    (hφ : ∀ x : A, IsUnit x → φ x ≠ 0)
    (fix : ∀ x : A, (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ x.val = x.val) → φ x = IsLocalRing.residue A x)
    (frac : ∀ x : A, ∃ y z : A, IsUnit z ∧ x * z = y ∧
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ y.val ∈ A) ∧
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ z.val ∈ A))
    (s : Finset A) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ x ∈ s, ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x := by
  classical
  choose y z hz he hy' hz' using frac
  let t := s.image y ∪ s.image z
  have ht (u : A) (hu : u ∈ t) :
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ u.val ∈ A := by
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
      exact hy' x
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
      exact hz' x
  obtain ⟨σ,hσ⟩ := simultaneous A φ fix t ht
  refine ⟨σ,fun x hx => ?_⟩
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

end
end ResearchSupport.Defs.Ramanujan.C3.FrobWork

namespace ResearchSupport.Defs.Ramanujan.C3.FrobWork
open Field IsLocalRing Polynomial
noncomputable section
variable {F : Type} [Field F] {v : Place F}

open scoped Pointwise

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

theorem construct_lift (F k : Type) [Field F] [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : Place F) : Nonempty (PlaceLift v) := by
  have hp : (ringChar F).Prime := by
    rw [← Algebra.ringChar_eq (RatFunc k) F, ← Algebra.ringChar_eq k (RatFunc k)]
    exact (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right
      (CharP.ringChar_ne_zero_of_finite k)
  let _ := residue_finite F k v
  let _ := Fintype.ofFinite (ResidueField v.val)
  have hq : 1 < Nat.card (ResidueField v.val) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  obtain ⟨A, ha⟩ := above_exists v
  obtain ⟨φ, he, fix⟩ := make_phi ha hp
  obtain ⟨σ, hσ⟩ := by_compact A φ
    (simultaneous_all A φ (fun _ hx => (hx.map φ).ne_zero) fix (fraction_all A))
  simp only [he] at hσ
  let g : A.decompositionSubgroup F :=
    ⟨σ, stable A σ _ (Nat.zero_lt_of_lt hq) hσ⟩
  refine ⟨⟨A, ha, hq, g⁻¹, ?_, compact_inertia A⟩⟩
  intro x
  rw [inv_inv]
  obtain ⟨u, rfl⟩ := residue_surjective x
  obtain ⟨y, hy, hr⟩ := hσ u
  change residue A (g • u) = _
  rw [show g • u = y from Subtype.ext hy.symm]
  exact hr

end
end ResearchSupport.Defs.Ramanujan.C3.FrobWork

open ResearchSupport.Defs.Ramanujan.C3.FrobWork in
theorem Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift : (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (v : ResearchSupport.Defs.Ramanujan.C3.Place F), Nonempty (ResearchSupport.Defs.Ramanujan.C3.PlaceLift v)) := by
  intro F k _ _ _ _ _ v
  exact construct_lift F k v
