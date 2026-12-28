import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.WDRestriction
-- SPDX-License-Identifier: Apache-2.0
-- Compactness, fractions and orbit polynomials adapted from GeometricFrobeniusLift.

namespace ResearchSupport.Defs.Ramanujan.C3.KummerWork
open Field Filter
open scoped Topology Pointwise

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
    (r : AlgebraicClosure F) (h : ∀ s : Finset A, ∃ σ : Gal(AlgebraicClosure F/F), σ r ≠ r ∧ ∀ x ∈ s,
      ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x) :
    ∃ σ : Gal(AlgebraicClosure F/F), σ r ≠ r ∧ ∀ x : A,
      ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x := by
  let := compact_aut F
  let S (x : A) : Set Gal(AlgebraicClosure F/F) :=
    {σ | σ r ≠ r ∧ ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x}
  have hc (x : A) : IsClosed (S x) := by
    apply isClosed_of_closure_subset
    intro g hg
    obtain ⟨σ, ⟨hn, y, hy, hφ⟩, he, er⟩ :=
      ((mem_closure_iff_frequently.mp hg).and_eventually ((ev_agree g x.val).and (ev_agree g r))).exists
    exact ⟨er ▸ hn, y, hy.trans he, hφ⟩
  have hf (s : Finset A) : (⋂ x ∈ s, S x).Nonempty := by
    obtain ⟨σ, hn, hσ⟩ := h s
    exact ⟨σ, Set.mem_iInter₂.mpr fun x hx => ⟨hn,hσ x hx⟩⟩
  obtain ⟨σ, hσ⟩ := CompactSpace.iInter_nonempty hc hf
  exact ⟨σ, (Set.mem_iInter.mp hσ 0).1, fun x => (Set.mem_iInter.mp hσ x).2⟩

end ResearchSupport.Defs.Ramanujan.C3.KummerWork

namespace ResearchSupport.Defs.Ramanujan.C3.KummerWork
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
end
end ResearchSupport.Defs.Ramanujan.C3.KummerWork

namespace ResearchSupport.Defs.Ramanujan.C3.KummerWork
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
end ResearchSupport.Defs.Ramanujan.C3.KummerWork

namespace ResearchSupport.Defs.Ramanujan.C3.KummerWork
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


theorem simultaneous_all (A : ValuationSubring (AlgebraicClosure F))
    (φ : A →+* IsLocalRing.ResidueField A)
    (hφ : ∀ x : A, IsUnit x → φ x ≠ 0)
    (r : AlgebraicClosure F)
    (simultaneous : ∀ t : Finset A, (∀ x ∈ t, ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ x.val ∈ A) →
      ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ r ≠ r ∧
        ∀ x ∈ t, ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x)
    (frac : ∀ x : A, ∃ y z : A, IsUnit z ∧ x * z = y ∧
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ y.val ∈ A) ∧
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ z.val ∈ A))
    (s : Finset A) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ r ≠ r ∧ ∀ x ∈ s, ∃ y : A, y.val = σ x.val ∧ IsLocalRing.residue A y = φ x := by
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
  obtain ⟨σ,hnn,hσ⟩ := simultaneous t ht
  refine ⟨σ,hnn,fun x hx => ?_⟩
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
end ResearchSupport.Defs.Ramanujan.C3.KummerWork

namespace ResearchSupport.Defs.Ramanujan.C3.KummerWork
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



private theorem tests (A : ValuationSubring (AlgebraicClosure F)) (r : AlgebraicClosure F)
    (hf : ∀ g : A.inertiaSubgroup F, g.val.val r = r) :
    ∃ s : Finset A, (∀ x ∈ s, ∀ σ : Gal(AlgebraicClosure F/F), σ x.val ∈ A) ∧
      ∀ σ : Gal(AlgebraicClosure F/F), σ r ≠ r →
        ¬ ∀ x ∈ s, ∃ y : A, y.val = σ x.val ∧ residue A y = residue A x := by
  classical
  by_contra h
  push Not at h
  obtain ⟨σ,hn,hσ⟩ := by_compact A (residue A) r
    (simultaneous_all A (residue A) (fun _ hx => (hx.map _).ne_zero) r h (fraction_all A))
  let g : A.decompositionSubgroup F := ⟨σ,stable A σ 1 (by decide) (by simpa using hσ)⟩
  apply hn
  apply hf ⟨g,?_⟩
  change residueAction F A g = 1
  ext x
  obtain ⟨u,rfl⟩ := residue_surjective x
  obtain ⟨y,hy,hr⟩ := hσ u
  change residue A (g • u) = residue A u
  rw [show g • u = y from Subtype.ext hy.symm,hr]

set_option maxHeartbeats 1200000 in
private theorem weighted (A : ValuationSubring (AlgebraicClosure F)) (r : AlgebraicClosure F)
    (hr : r ≠ 0) (hi : ∀ σ : Gal(AlgebraicClosure F/F), σ r / r ∈ A)
    (hf : ∀ g : A.inertiaSubgroup F, g.val.val r = r) :
    ∃ u : A, IsUnit u ∧ ∀ σ : Gal(AlgebraicClosure F/F), σ (r * u.val) = r * u.val := by
  classical
  obtain ⟨s,hs,sep⟩ := tests A r hf
  let t : Gal(AlgebraicClosure F/F) → ↥s → A :=
    fun σ i => ⟨σ i.val.val, hs i.val i.property σ⟩
  have ht (σ) (i : ↥s) : (t σ i).val = σ i.val.val := rfl
  let U (y : AlgebraicClosure F) := (tuple_finite A s t ht).toFinset.filter
    (fun u => ∃ σ, t σ = u ∧ σ r ≠ y)
  have hU (y u) : u ∈ U y ↔ ∃ σ, t σ = u ∧ σ r ≠ y := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨Set.Finite.mem_toFinset _ |>.mpr
      (by obtain ⟨σ,e,_⟩ := h; exact ⟨σ,e⟩),h⟩⟩
  let Y := ((minpoly F r).aroots (AlgebraicClosure F)).toFinset
  have hY (y) : y ∈ Y ↔ ∃ σ : Gal(AlgebraicClosure F/F), σ r = y := by
    rw [Multiset.mem_toFinset,mem_aroots]
    constructor
    · exact fun h => minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic r) h.2
    · rintro ⟨σ,rfl⟩
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
      change aeval (σ.toAlgHom r) (minpoly F r) = 0
      rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  let w (y : AlgebraicClosure F) : A := if h : y / r ∈ A then ⟨_,h⟩ else 0
  have hw (y) (hy : y ∈ Y) : r * (w y).val = y := by
    obtain ⟨σ,rfl⟩ := (hY y).mp hy
    simp [w,hi σ]
    exact mul_div_cancel₀ _ hr
  let P := ∑ y ∈ Y, C (MvPolynomial.C (σ := ↥s) (w y)) * orbitPoly (U y)
  let f := residue A
  let v : ↥s → ResidueField A := fun i => f i.val
  have nz : P.map (MvPolynomial.map f) ≠ 0 := by
    intro e
    have he := congrArg (Polynomial.eval (form v)) e
    have mem : r ∈ Y := (hY _).mpr ⟨1,rfl⟩
    simp only [P,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,MvPolynomial.map_C,
      eval_finsetSum,eval_zero] at he
    rw [Finset.sum_eq_single_of_mem r mem] at he
    · have ew : w r = 1 := Subtype.ext (mul_left_cancel₀ hr ((hw r mem).trans (mul_one r).symm))
      rw [eval_mul,eval_C,ew,map_one,map_one,one_mul] at he
      obtain ⟨u,hu,eu⟩ := (orbit_root _ _ _).mp he
      obtain ⟨σ,rfl,hn⟩ := (hU _ _).mp hu
      exact sep σ hn fun x hx => ⟨t σ ⟨x,hx⟩,rfl,(congrFun eu ⟨x,hx⟩).symm⟩
    · intro y _ hn
      rw [eval_mul]
      exact mul_eq_zero_of_right _ ((orbit_root _ f v).mpr
        ⟨t 1,(hU _ _).mpr ⟨1,rfl,Ne.symm hn⟩,rfl⟩)
  obtain ⟨n,d,hd⟩ : ∃ n d, f ((P.coeff n).coeff d) ≠ 0 := by
    by_contra! h
    apply nz
    ext n : 2
    apply MvPolynomial.ext
    intro d
    rw [Polynomial.coeff_map,MvPolynomial.coeff_map,h,coeff_zero]
    rfl
  refine ⟨_,(residue_ne_zero_iff_isUnit _).mp hd,?_⟩

  intro σ
  have equiv (y : AlgebraicClosure F) :
      (orbitPoly (U y)).map (MvPolynomial.map (σ.toRingHom.comp A.subtype)) =
      (orbitPoly (U (σ y))).map (MvPolynomial.map A.subtype) := by
    have lift (u : ↥s → A) (hu : u ∈ U y) :
        ∃ z ∈ U (σ y), ∀ i, σ (u i).val = (z i).val := by
      obtain ⟨τ,rfl,hn⟩ := (hU _ _).mp hu
      exact ⟨t (τ.trans σ), (hU _ _).mpr ⟨_,rfl,σ.injective.ne hn⟩, fun i => rfl⟩
    choose g hg eg using lift
    rw [orbit_map, orbit_map]
    refine Finset.prod_bij g hg ?_ ?_ ?_
    · intro u hu z hz h
      funext i
      apply Subtype.ext
      apply σ.injective
      rw [eg u hu, eg z hz, h]
    · intro z hz
      obtain ⟨τ,rfl,hn⟩ := (hU _ _).mp hz
      let u := t (τ.trans σ.symm)
      have hu : u ∈ U y := (hU _ _).mpr ⟨_,rfl,fun e => hn (σ.symm_apply_eq.mp e)⟩
      refine ⟨u,hu,?_⟩
      funext i
      apply Subtype.ext
      rw [← eg u hu, ht]
      simp [ht]
    · intro u hu
      have h : (fun i => (σ.toRingHom.comp A.subtype) (u i)) =
          fun i => A.subtype (g u hu i) := funext (eg u hu)
      rw [h]
  have key : r * A.subtype ((P.coeff n).coeff d) =
      ∑ y ∈ Y, y * A.subtype ((((orbitPoly (U y)).coeff n).coeff d)) := by
    simp only [P,finsetSum_coeff,MvPolynomial.coeff_sum,coeff_C_mul,MvPolynomial.coeff_C_mul,
      map_sum,map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← mul_assoc,show r * A.subtype (w y) = y from hw y hy]
  change σ (r * A.subtype _) = r * A.subtype _
  rw [key,map_sum]
  have ym (ρ : Gal(AlgebraicClosure F/F)) (y) (hy : y ∈ Y) : ρ y ∈ Y := by
    obtain ⟨τ,rfl⟩ := (hY _).mp hy
    exact (hY _).mpr ⟨τ.trans ρ,rfl⟩
  refine Finset.sum_bij (fun y _ => σ y) (ym σ) (fun _ _ _ _ e => σ.injective e)
    (fun y hy => ⟨σ.symm y,ym σ.symm y hy,σ.apply_symm_apply y⟩) ?_
  intro y _
  rw [map_mul]
  congr 1
  have e := congrArg (fun Q : Polynomial (MvPolynomial ↥s (AlgebraicClosure F)) =>
    (Q.coeff n).coeff d) (equiv y)
  simp only [Polynomial.coeff_map,MvPolynomial.coeff_map] at e
  exact e


private theorem impossible {ℓ : ℕ} [Fact ℓ.Prime] (p : PlaceLift v) (t : TameSystem p ℓ)
    (hf : ∀ g : p.A.inertiaSubgroup F, g.val.val (t.roots 1) = t.roots 1) : False := by
  let : IsDiscreteValuationRing v.val := v.property
  let i := algebraMap F (AlgebraicClosure F)
  let j := i.comp v.val.subtype
  let r := t.roots 1
  let V := p.A.valuation
  have hp : ℓ.Prime := Fact.out
  have hm (x : F) : i x ∈ p.A ↔ x ∈ v.val := by
    rw [← ValuationSubring.mem_comap,show p.A.comap i = v.val from p.above]
  have hj (x : v.val) : j x ∈ p.A := (hm _).mpr x.property
  have hu (u : v.valˣ) : V (j u) = 1 := by
    apply le_antisymm ((p.A.valuation_le_one_iff _).mpr (hj _))
    have h := mul_le_mul_of_nonneg_left ((p.A.valuation_le_one_iff _).mpr (hj ↑u⁻¹))
      (show 0 ≤ V (j u) from zero_le)
    change V (j u) * V (j ↑u⁻¹) ≤ V (j u) * 1 at h
    rwa [← map_mul,← map_mul,Units.mul_inv,map_one,map_one,mul_one] at h
  have e : r ^ ℓ = j t.uniformizer := (t.compatible 0).trans t.first
  have hn : j t.uniformizer ≠ 0 :=
    (map_ne_zero_iff i i.injective).mpr ((map_ne_zero_iff _ v.val.subtype_injective).mpr t.nonzero)
  have hr : r ≠ 0 := fun h => hn (by rw [← e,h,zero_pow hp.ne_zero])
  have hir := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr t.generates.symm
  have lt : V (j t.uniformizer) < 1 := by
    apply p.A.mem_nonunits_iff.mp
    apply p.A.mem_nonunits_iff_or.mpr
    right
    change (i t.uniformizer.val)⁻¹ ∉ p.A
    rw [← map_inv₀,hm]
    intro hi
    apply hir.not_isUnit
    refine isUnit_of_dvd_one ⟨⟨_,hi⟩,Subtype.ext ?_⟩
    exact (mul_inv_cancel₀ (show t.uniformizer.val ≠ 0 from fun h => t.nonzero (Subtype.ext h))).symm
  have hi (σ : Gal(AlgebraicClosure F/F)) : σ r / r ∈ p.A := by
    rw [← p.A.valuation_le_one_iff]
    apply le_of_not_gt
    intro h
    have a := one_lt_pow₀ h hp.ne_zero
    rw [← map_pow,div_pow,← map_pow,e,show σ (j t.uniformizer) = j t.uniformizer from
      σ.commutes _,div_self hn,map_one] at a
    exact lt_irrefl _ a
  obtain ⟨u,hu',fix⟩ := weighted p.A r hr hi hf
  obtain ⟨n,x,hx⟩ := fixed_pow (ringExpChar F) _ fix
  have hv : V (i x) = V r ^ ringExpChar F ^ n := by
    change i x = _ at hx
    rw [hx,map_pow,map_mul,show V u.val = 1 from (p.A.valuation_eq_one_iff _).mp hu',mul_one]
  have vr : V r ^ ℓ = V (j t.uniformizer) := by rw [← map_pow,e]
  have hxr : x ∈ v.val := by
    rw [← hm,← p.A.valuation_le_one_iff]
    change V (i x) ≤ 1
    rw [hv]
    apply pow_le_one₀ zero_le
    exact le_of_not_gt fun h => ((one_lt_pow₀ h hp.ne_zero).trans_le (vr.le.trans lt.le)).false
  let b : v.val := ⟨x,hxr⟩
  have hb : b ≠ 0 := by
    intro h
    have h0 : i x = 0 := congrArg j h |>.trans (map_zero j)
    rw [h0,map_zero] at hv
    exact (pow_ne_zero _ (V.ne_zero_iff.mpr hr)) hv.symm
  obtain ⟨m,a,ha⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hir
  change V (j b) = _ at hv
  rw [ha,map_mul,map_pow,map_mul,hu,one_mul,map_pow] at hv
  have eq : m * ℓ = ringExpChar F ^ n := by
    apply (pow_right_strictAnti₀ (pos_iff_ne_zero.mpr (V.ne_zero_iff.mpr hn)) lt).injective
    dsimp only
    rw [pow_mul,hv,← pow_mul,mul_comm, pow_mul,vr]
  have hd := hp.dvd_of_dvd_pow (show ℓ ∣ ringExpChar F ^ n from ⟨m,eq.symm.trans (mul_comm _ _)⟩)
  rcases expChar_is_prime_or_one F (ringExpChar F) with h | h
  · have := (expChar_prime_iff F h).mp (inferInstance : ExpChar F (ringExpChar F))
    exact t.different ((ringChar.eq F _).trans ((Nat.prime_dvd_prime_iff_eq hp h).mp hd).symm)
  · rw [h] at hd
    exact hp.not_dvd_one hd

end
end ResearchSupport.Defs.Ramanujan.C3.KummerWork
open ResearchSupport.Defs.Ramanujan.C3


theorem Conjectures.GeneralizedRamanujan.KummerInertiaNonzero : (by
  classical
  exact ∀ (F : Type) [Field F] (v : ResearchSupport.Defs.Ramanujan.C3.Place F) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (ℓ : ℕ) [Fact ℓ.Prime] (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ) (ι : PadicAlgCl ℓ ≃+* ℂ), (∃ a : p.frame.degree.ker, ResearchSupport.Defs.Ramanujan.C3.tameValue t ι a ≠ 0)) := by
  intro F _ v p ℓ _ t ι
  by_contra! h
  apply KummerWork.impossible p t
  intro g
  let a : p.frame.degree.ker := ⟨p.inertiaMap g,rfl⟩
  have hz := h a
  unfold tameValue at hz
  have ht : (t.tame a).toAdd = 0 := by
    simpa using hz
  change a.val.val.2.val (t.roots 1) = _
  rw [t.kummer,ht,map_zero,ZMod.val_zero,pow_zero,one_mul]
