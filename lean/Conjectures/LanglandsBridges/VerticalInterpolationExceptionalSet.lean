import Mathlib

private theorem viDim_normal {k B A : Type} [Field k] [CommRing B] [IsDomain B]
    [CommRing A] [Algebra k B] [Algebra k A]
    (g : B →ₐ[k] A) (hg : Function.Injective g) (hgi : g.IsIntegral) :
    ringKrullDim A ≤ ringKrullDim B ∧
      ∃ P : Ideal A, P.IsPrime ∧ Function.Injective ((Ideal.Quotient.mkₐ k P).comp g) := by
  let : Algebra B A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral B A := ⟨hgi⟩
  constructor
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A))
    intro p q hpq
    exact Ideal.IsIntegral.under_lt_under (R:=B) (I:=p.asIdeal) (J:=q.asIdeal) hpq
  · have h0 : (⊥ : Ideal A).under B ≤ ⊥ := by
      intro x hx
      change g x = 0 at hx
      exact hg (hx.trans (map_zero g).symm)
    obtain ⟨P,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) ⊥ h0
    refine ⟨P,hp,?_⟩
    intro x y h
    change Ideal.Quotient.mk P (g x) = Ideal.Quotient.mk P (g y) at h
    rw [Ideal.Quotient.eq,← map_sub] at h
    have hm : x-y ∈ P.under B := h
    rw [he] at hm
    exact sub_eq_zero.mp hm

private theorem viDim_coords {k I A : Type} [Field k] [Fintype I] [CommRing A]
    [IsDomain A] [Algebra k A] (π : MvPolynomial I k →ₐ[k] A) (hπ : Function.Surjective π)
    {N d : ℕ} (f : MvPolynomial (Fin N) k →ₐ[k] A) (hf : Function.Injective f)
    (h : ∀ J : Finset I, AlgebraicIndependent k (fun i : ↥J => π (MvPolynomial.X i.val)) →
      J.card ≤ d) : N ≤ d := by
  classical
  let z : I → A := π ∘ MvPolynomial.X
  have hspan : Algebra.adjoin k (Set.range z) = ⊤ := by
    rw [← MvPolynomial.aeval_range,show MvPolynomial.aeval z = π from
      (MvPolynomial.aeval_unique π).symm]
    exact (AlgHom.range_eq_top π).mpr hπ
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range z)) A := by
    rw [Algebra.isAlgebraic_def]
    intro x
    exact isAlgebraic_algebraMap (A:=A) (⟨x,by rw [hspan]; trivial⟩ : Algebra.adjoin k (Set.range z))
  obtain ⟨T,hT,hbasis⟩ := exists_isTranscendenceBasis_subset (R:=k) (Set.range z)
  let : Fintype T := ((Set.finite_range z).subset hT).fintype
  have hN : N ≤ Fintype.card T := by
    have hi := (MvPolynomial.algebraicIndependent_X (Fin N) k).map' hf
    have hx := hi.cardinalMk_le_trdeg.trans hbasis.cardinalMk_eq_trdeg.ge
    simpa only [Cardinal.mk_fintype,Fintype.card_fin,Nat.cast_le] using hx
  choose g hg using fun x : T => hT x.property
  have hi : Function.Injective g := by
    intro x y he
    exact Subtype.ext ((hg x).symm.trans ((congrArg z he).trans (hg y)))
  let J := Finset.univ.image g
  have hr : ∀ i : ↥J, ∃ x : T, g x = i.val := by
    intro i
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp i.property
    exact ⟨x,hx⟩
  choose r hr using hr
  have hir : Function.Injective r := by
    intro x y he
    exact Subtype.ext ((hr x).symm.trans ((congrArg g he).trans (hr y)))
  have he : (fun i : ↥J => z i.val) = (Subtype.val : T → A) ∘ r := by
    funext i
    exact (congrArg z (hr i)).symm.trans (hg (r i))
  have hj : AlgebraicIndependent k (fun i : ↥J => z i.val) := by
    rw [he]
    exact hbasis.1.comp r hir
  have hd := h J hj
  rw [show J.card = Fintype.card T by rw [show J = Finset.univ.image g by rfl,Finset.card_image_of_injective _ hi,Finset.card_univ]] at hd
  exact hN.trans hd

private theorem viDim_generic {k I D : Type} [Field k] [CommRing D]
    [IsDomain D] [Algebra k D] {d : ℕ} (F : Set (MvPolynomial I k))
    (π : MvPolynomial I k →ₐ[k] D) (hπ : ∀ f ∈ F, π f = 0)
    (hbound : ∀ (K : Type) [Field K] [Algebra k K] (x : I → K),
      (∀ f ∈ F, MvPolynomial.aeval x f = 0) →
      ∀ J : Finset I, AlgebraicIndependent k (fun i : ↥J => x i.val) → J.card ≤ d) :
    ∀ J : Finset I, AlgebraicIndependent k (fun i : ↥J => π (MvPolynomial.X i.val)) →
      J.card ≤ d := by
  intro J hJ
  let K := FractionRing D
  let ι : D →ₐ[k] K := IsScalarTower.toAlgHom k D K
  have hi : Function.Injective ι := IsFractionRing.injective D K
  let x : I → K := (ι.comp π) ∘ MvPolynomial.X
  have hvan (f : MvPolynomial I k) (hf : f ∈ F) : MvPolynomial.aeval x f = 0 := by
    unfold x
    rw [← MvPolynomial.aeval_unique (ι.comp π),AlgHom.comp_apply,hπ f hf,map_zero]
  apply hbound K x hvan J
  exact hJ.map' (f:=ι) hi

noncomputable def viDesc {k I : Type} [Field k] [Fintype I] (d : ℕ) (s : (I → k) → Prop) : Prop :=
  ∃ F : Set (MvPolynomial I k),
    (∀ x : I → k, s x ↔ ∀ f ∈ F, MvPolynomial.eval x f = 0) ∧
    ∀ (K : Type) [Field K] [Algebra k K] (x : I → K),
      (∀ f ∈ F, MvPolynomial.aeval x f = 0) →
      ∀ J : Finset I, AlgebraicIndependent k (fun i : ↥J => x i.val) → J.card ≤ d

private theorem viDim {k I : Type} [Field k] [Fintype I] (d : ℕ) (s : (I → k) → Prop)
    (hs : viDesc d s) :
    let L : Ideal (MvPolynomial I k) :=
      ⨅ y : {y : I → k // s y}, RingHom.ker (MvPolynomial.eval y.val)
    (∀ y, (s y ↔ ∀ f ∈ L, MvPolynomial.eval y f = 0)) ∧
    ringKrullDim (MvPolynomial I k ⧸ L) ≤ (↑((d : ℕ) : ENat) : WithBot ENat) := by
  classical
  intro L
  obtain ⟨F,hF,hbound⟩ := hs
  have hFL (f : MvPolynomial I k) (hf : f ∈ F) : f ∈ L := by
    apply Ideal.mem_iInf.mpr
    intro y
    exact (hF y.val).mp y.property f hf
  constructor
  · intro y
    constructor
    · intro hy f hf
      exact Ideal.mem_iInf.mp hf ⟨y,hy⟩
    · intro hy
      exact (hF y).mpr (fun f hf => hy f (hFL f hf))
  let A := MvPolynomial I k ⧸ L
  rcases subsingleton_or_nontrivial A with hA|hA
  · change ringKrullDim A ≤ _
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  obtain ⟨N,g,hg,hgi⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨hkr,P,hP,hpinj⟩ := viDim_normal g hg hgi
  let π : MvPolynomial I k →ₐ[k] (A ⧸ P) :=
    (Ideal.Quotient.mkₐ k P).comp (Ideal.Quotient.mkₐ k L)
  have hπ : Function.Surjective π :=
    (Ideal.Quotient.mkₐ_surjective k P).comp (Ideal.Quotient.mkₐ_surjective k L)
  have hN : N ≤ d := by
    refine viDim_coords π hπ _ hpinj ?_
    refine viDim_generic F π ?_ hbound
    intro f hf
    have h0 : Ideal.Quotient.mkₐ k L f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hFL f hf)
    rw [show π = (Ideal.Quotient.mkₐ k P).comp (Ideal.Quotient.mkₐ k L) by rfl,
      AlgHom.comp_apply,h0,map_zero]
  refine hkr.trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
  exact_mod_cast hN

-- The full-column minor and scalar extension arguments adapt the matrix
-- lemmas of CriticalInterpolationExceptionalDimension. Here we stack all
-- three coefficient families and count coordinates algebraic over the
-- field generated by their powers, allowing any positive exponent.
namespace VIMat
open Matrix Module

variable {k K I J : Type} [Field k] [Field K] [Fintype J]

theorem inj_mulVec_iff (M : Matrix I J k) :
    Function.Injective M.mulVec ↔ ∀ v, M.mulVec v = 0 → v = 0 :=
  (LinearMap.ker_eq_bot (f := M.mulVecLin)).symm.trans LinearMap.ker_eq_bot'

theorem row_selection [Fintype I] [DecidableEq J] {M : Matrix I J k}
    (h : Function.Injective M.mulVec) :
    ∃ r : J → I, (M.submatrix r id).det ≠ 0 := by
  classical
  have hc : finrank k (Submodule.span k (Set.range M.row)) = Fintype.card J := by
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank,
      LinearMap.finrank_range_of_inj (show Function.Injective M.mulVecLin from h),
      Module.finrank_pi]
  obtain ⟨f, hf, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range M.row)
  let e := Fintype.equivOfCardEq (α := J)
    (β := Fin (finrank k (Submodule.span k (Set.range M.row)))) (by simp [hc])
  choose r hr using hf
  let A := M.submatrix (r ∘ e) id
  have hrow : A.row = f ∘ e := by
    funext i
    exact hr (e i)
  have hli' : LinearIndependent k A.row := hrow.symm ▸ hli.comp e e.injective
  have hA : Function.Injective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mpr hli'.mulVec_surjective
  refine ⟨r ∘ e, fun hz => ?_⟩
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact hv ((inj_mulVec_iff A).mp hA v he)

theorem all_minors [Fintype I] [DecidableEq J] (M : Matrix I J k) :
    (∃ v, v ≠ 0 ∧ M.mulVec v = 0) ↔ ∀ r : J → I, (M.submatrix r id).det = 0 := by
  constructor
  · rintro ⟨v, hv, he⟩ r
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    funext i
    exact congrFun he (r i)
  · intro h
    by_contra! he
    obtain ⟨r, hr⟩ := row_selection ((inj_mulVec_iff M).mpr
      (fun v hz => by_contra fun hv => he v hv hz))
    exact hr (h r)

theorem inj_map [Fintype I] (ι : k →+* K) {M : Matrix I J k}
    (h : Function.Injective M.mulVec) : Function.Injective (M.map ι).mulVec := by
  classical
  obtain ⟨r, hr⟩ := row_selection h
  apply (inj_mulVec_iff _).mpr
  intro v he
  by_contra hv
  have hz := (all_minors (M.map ι)).mp ⟨v, hv, he⟩ r
  apply hr
  apply ι.injective
  rw [map_zero, ι.map_det]
  exact hz


variable [Algebra k K]

-- The algebraic matroid counts independent coordinates in a generated field.
theorem card_le_of_adjoin {e : ℕ} (he : 0 < e) {z : I → K} [Fintype I] (hz : AlgebraicIndependent k z)
    {H : Finset K} (hmem : ∀ i, z i ^ e ∈ IntermediateField.adjoin k (H : Set K)) :
    Fintype.card I ≤ H.card := by
  classical
  let M := AlgebraicIndependent.matroid k K
  have hi : M.Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hz.to_subtype_range
  have hc : Set.range z ⊆ M.closure (H : Set K) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (Subalgebra.mem_algebraicClosure _ _).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp
        (IsAlgebraic.of_pow he (isAlgebraic_algebraMap (A := K)
          (⟨z i ^ e, hmem i⟩ : IntermediateField.adjoin k (H : Set K)))))
  have h := hi.encard_le_eRk_of_subset hc
  rw [M.eRk_closure_eq] at h
  have hl := h.trans (M.eRk_le_encard _)
  rw [hz.injective.encard_range, ENat.card_eq_coe_fintype_card,
    Set.encard_coe_eq_coe_finsetCard] at hl
  exact_mod_cast hl

open MvPolynomial
variable [Fintype I]

theorem equations (A B C : Matrix I J k) (e : ℕ) :
    ∃ F : Set (MvPolynomial (Fin 2 × I) k),
      ∀ (L : Type) [Field L] [Algebra k L] (x : Fin 2 × I → L),
      let ι := algebraMap k L
      (∃ u : J → L, u ≠ 0 ∧ ∀ i, (A.map ι).mulVec u i +
        (B.map ι).mulVec u i * x (0,i)^e + (C.map ι).mulVec u i * x (1,i)^e = 0) ↔
      ∀ f ∈ F, MvPolynomial.aeval x f = 0 := by
  classical
  let M : Matrix I J (MvPolynomial (Fin 2 × I) k) := Matrix.of fun i j =>
    MvPolynomial.C (A i j) + MvPolynomial.C (B i j) * X (0,i)^e +
      MvPolynomial.C (C i j) * X (1,i)^e
  refine ⟨Set.range (fun r : J → I => (M.submatrix r id).det), ?_⟩
  intro L _ _ x ι
  let φ : MvPolynomial (Fin 2 × I) k →ₐ[k] L := aeval x
  have hm (u : J → L) (i : I) :
      (M.map φ).mulVec u i = (A.map ι).mulVec u i +
        (B.map ι).mulVec u i * x (0,i)^e + (C.map ι).mulVec u i * x (1,i)^e := by
    simp only [M, φ, ι, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      map_add, map_mul, map_pow, aeval_C, aeval_X, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, mul_right_comm _ (x (0,i)^e), mul_right_comm _ (x (1,i)^e)]
  simp only [Set.forall_mem_range, AlgHom.map_det]
  change _ ↔ ∀ r : J → I, ((M.map φ).submatrix r id).det = 0
  rw [← all_minors]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, funext fun i => (hm u i).trans (he i)⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, fun i => (hm u i).symm.trans (congrFun he i)⟩

-- Stack all three restrictions to transfer the common zero bound to K.
theorem common_zeros [DecidableEq k] {z : ℕ} (A B C : Matrix I J k)
    (hz : ∀ v : J → k, v ≠ 0 → (Finset.univ.filter fun i =>
      A.mulVec v i = 0 ∧ B.mulVec v i = 0 ∧ C.mulVec v i = 0).card ≤ z)
    (u : J → K) (hu : u ≠ 0) (Z : Finset I)
    (hZ : ∀ i ∈ Z, (A.map (algebraMap k K)).mulVec u i = 0 ∧
      (B.map (algebraMap k K)).mulVec u i = 0 ∧
      (C.map (algebraMap k K)).mulVec u i = 0) : Z.card ≤ z := by
  by_contra! hd
  let M : Matrix (↥Z ⊕ ↥Z ⊕ ↥Z) J k :=
    Matrix.of (Sum.elim (fun i => A i.val)
      (Sum.elim (fun i => B i.val) (fun i => C i.val)))
  have hi : Function.Injective M.mulVec := by
    apply (inj_mulVec_iff _).mpr
    intro v hv
    by_contra hne
    have hsub : Z ⊆ Finset.univ.filter (fun i =>
        A.mulVec v i = 0 ∧ B.mulVec v i = 0 ∧ C.mulVec v i = 0) := by
      intro i hi
      let a : ↥Z := ⟨i, hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hv (.inl a),
        congrFun hv (.inr (.inl a)), congrFun hv (.inr (.inr a))⟩
    exact hd.not_ge ((Finset.card_le_card hsub).trans (hz v hne))
  apply hu
  apply (inj_mulVec_iff _).mp (inj_map (algebraMap k K) hi) u
  funext a
  rcases a with i | (i | i)
  · exact (hZ _ i.property).1
  · exact (hZ _ i.property).2.1
  · exact (hZ _ i.property).2.2

end VIMat

namespace VIMat
open Matrix
open scoped Classical
variable {k K I J : Type} [Field k] [Field K] [Algebra k K]

theorem eval_mem [Fintype J] (A : Matrix I J k) (u : J → K)
    (F : IntermediateField k K) (hu : ∀ j, u j ∈ F) (i : I) :
    (A.map (algebraMap k K)).mulVec u i ∈ F := by
  exact F.sum_mem fun j _ => F.mul_mem (F.algebraMap_mem _) (hu j)

theorem solve_coordinate (F : IntermediateField k K) {a b c x y : K}
    (hb : b ≠ 0) (he : a + b*x + c*y = 0)
    (ha' : a ∈ F) (hb' : b ∈ F) (hc' : c ∈ F) (hy : y ∈ F) : x ∈ F := by
  have hex : x = -(a + c*y) / b := by
    rw [eq_div_iff hb, mul_comm x, eq_neg_iff_add_eq_zero, ← add_assoc, add_comm (b*x)]
    exact he
  rw [hex]
  exact F.div_mem (F.neg_mem (F.add_mem ha' (F.mul_mem hc' hy))) hb'

-- Choose one powered coordinate on each row, both on each common zero row.
theorem coordinates [Fintype I] (k : Type) [Field k] [Algebra k K]
    (a b c : I → K) (x : Fin 2 × I → K) {e : ℕ} (he : 0 < e)
    (heq : ∀ i, a i + b i*x (0,i)^e + c i*x (1,i)^e = 0)
    (H : Finset K)
    (ha : ∀ i, a i ∈ IntermediateField.adjoin k (H : Set K))
    (hb : ∀ i, b i ∈ IntermediateField.adjoin k (H : Set K))
    (hc : ∀ i, c i ∈ IntermediateField.adjoin k (H : Set K))
    (S : Finset (Fin 2 × I)) (hs : AlgebraicIndependent k (fun i : ↥S => x i.val)) :
    S.card ≤ H.card + Fintype.card I +
      (Finset.univ.filter (fun i => b i = 0 ∧ c i = 0)).card := by
  let Z := Finset.univ.filter (fun i => b i = 0 ∧ c i = 0)
  let f := fun i => if b i = 0 then x (0,i)^e else x (1,i)^e
  let y := fun i => x (1,i)^e
  let G := H ∪ Finset.univ.image f ∪ Z.image y
  let F := IntermediateField.adjoin k (G : Set K)
  have hsub : IntermediateField.adjoin k (H : Set K) ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    apply IntermediateField.subset_adjoin
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hw)))
  have hxy (i : I) : x (0,i)^e ∈ F ∧ x (1,i)^e ∈ F := by
    have hfi : f i ∈ F := by
      apply IntermediateField.subset_adjoin
      exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inr (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
    by_cases h : b i = 0
    · have hxi : x (0,i)^e ∈ F := by simpa [f, h] using hfi
      refine ⟨hxi, ?_⟩
      by_cases h' : c i = 0
      · apply IntermediateField.subset_adjoin
        exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem y
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h, h'⟩)))
      have he' := heq i
      rw [add_right_comm] at he'
      exact solve_coordinate F h' he' (hsub (ha i)) (hsub (hc i)) (hsub (hb i)) hxi
    · have hyi : x (1,i)^e ∈ F := by simpa [f, h] using hfi
      exact ⟨solve_coordinate F h (heq i) (hsub (ha i)) (hsub (hb i)) (hsub (hc i)) hyi, hyi⟩
  have hm (i : ↥S) : x i.val ^ e ∈ F := by
    rcases i with ⟨⟨r, i⟩, _⟩
    fin_cases r
    · exact (hxy i).1
    · exact (hxy i).2
  have hcard := card_le_of_adjoin he hs (H := G) hm
  rw [Fintype.card_coe] at hcard
  have hu : (Finset.univ.image f).card ≤ Fintype.card I := Finset.card_image_le
  exact hcard.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hu _))
    Finset.card_image_le))

end VIMat

private theorem viMat {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {m z d e : ℕ} (he : 0 < e)
    [DecidableEq k] (A B C : W →ₗ[k] (Fin m → k))
    (hcard : m + z + Module.finrank k W ≤ d)
    (hz : ∀ v, v ≠ 0 → (Finset.univ.filter fun i =>
      A v i = 0 ∧ B v i = 0 ∧ C v i = 0).card ≤ z) :
    viDesc d (fun y : Fin 2 × Fin m → k =>
      ∃ v : W, v ≠ 0 ∧ ∀ i, A v i + B v i * y (0,i)^e + C v i * y (1,i)^e = 0) := by
  classical
  let U := Fin (Module.finrank k W)
  let T : (U → k) ≃ₗ[k] W := (Module.finBasis k W).equivFun.symm
  let mat := fun E : W →ₗ[k] (Fin m → k) => LinearMap.toMatrix' (E.comp T.toLinearMap)
  have hmat (E : W →ₗ[k] (Fin m → k)) (v : U → k) : (mat E).mulVec v = E (T v) :=
    LinearMap.toMatrix'_mulVec _ _
  have hz' (v : U → k) (hv : v ≠ 0) :
      (Finset.univ.filter fun i => (mat A).mulVec v i = 0 ∧
        (mat B).mulVec v i = 0 ∧ (mat C).mulVec v i = 0).card ≤ z := by
    simp only [hmat]
    exact hz _ (T.map_ne_zero_iff.mpr hv)
  obtain ⟨F, hF⟩ := VIMat.equations (mat A) (mat B) (mat C) e
  refine ⟨F, ?_, ?_⟩
  · intro x
    have hid (D : Matrix (Fin m) U k) : D.map (algebraMap k k) = D := by ext; rfl
    have h := hF k x
    simp only [hid, hmat, MvPolynomial.aeval_eq_eval] at h
    rw [← h]
    constructor
    · rintro ⟨v, hv, hvx⟩
      obtain ⟨u, rfl⟩ := T.surjective v
      exact ⟨u, T.map_ne_zero_iff.mp hv, hvx⟩
    · rintro ⟨u, hu, hux⟩
      exact ⟨T u, T.map_ne_zero_iff.mpr hu, hux⟩
  intro K _ _ x hx S hs
  obtain ⟨u, hu, heq⟩ := (hF K x).mpr hx
  let a := ((mat A).map (algebraMap k K)).mulVec u
  let b := ((mat B).map (algebraMap k K)).mulVec u
  let c := ((mat C).map (algebraMap k K)).mulVec u
  let Z := Finset.univ.filter (fun i => b i = 0 ∧ c i = 0)
  have hZ : Z.card ≤ z := by
    apply VIMat.common_zeros (mat A) (mat B) (mat C) hz' u hu Z
    intro i hi
    obtain ⟨hb, hc⟩ := (Finset.mem_filter.mp hi).2
    have hv : a i + b i * x (0,i)^e + c i * x (1,i)^e = 0 := heq i
    exact ⟨by simpa [hb, hc] using hv, hb, hc⟩
  let H := Finset.univ.image u
  have hH : H.card ≤ Module.finrank k W := by
    simpa [U] using (Finset.card_image_le (f := u) (s := Finset.univ))
  have hum (i : U) : u i ∈ IntermediateField.adjoin k (H : Set K) :=
    IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
  have hS : S.card ≤ H.card + Fintype.card (Fin m) + Z.card :=
    VIMat.coordinates k a b c x he heq H (VIMat.eval_mem (mat A) u _ hum)
      (VIMat.eval_mem (mat B) u _ hum) (VIMat.eval_mem (mat C) u _ hum) S hs
  rw [Fintype.card_fin] at hS
  omega


namespace VIHZ
variable {k : Type} [Field k]

private def Low (x : HahnSeries ℤ k) (a : ℤ) : Prop :=
  (a : WithTop ℤ) ≤ x.orderTop

variable {x y : HahnSeries ℤ k} {a b : ℤ}

private theorem Low.iff : Low x a ↔ ∀ j : ℤ, j < a → x.coeff j = 0 := by
  simp only [Low, HahnSeries.le_orderTop_iff_forall, WithTop.coe_lt_coe]

private theorem Low.weaken (h : Low x a) (hba : b ≤ a) : Low x b :=
  (WithTop.coe_le_coe.mpr hba).trans h

private theorem Low.add (hx : Low x a) (hy : Low y a) : Low (x + y) a :=
  (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_add

private theorem Low.sub (hx : Low x a) (hy : Low y a) : Low (x - y) a :=
  (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_sub

private theorem Low.neg (hx : Low x a) : Low (-x) a := by
  unfold Low
  rw [HahnSeries.orderTop_neg]
  exact hx

private theorem Low.smul (hx : Low x a) (c : k) : Low (c • x) a :=
  le_trans hx (HahnSeries.orderTop_le_orderTop_smul c x)

private theorem Low.mul (hx : Low x a) (hy : Low y b) : Low (x * y) (a + b) := by
  unfold Low at *
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add hx hy

private theorem Low.sqrt (hx : Low (x*x) (a + a)) : Low x a := by
  unfold Low at *
  rw [HahnSeries.orderTop_mul, WithTop.coe_add] at hx
  generalize x.orderTop = s at *
  cases s with
  | top => exact le_top
  | coe v =>
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hx
    rw [WithTop.coe_le_coe]
    omega

private theorem Low.cancel (h : Low (x*x*y) 0) (hx : x.coeff (-a) ≠ 0) :
    Low y (a+a) := by
  unfold Low at *
  have hle := HahnSeries.orderTop_le_of_coeff_ne_zero hx
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul] at h
  have h' := h.trans (add_le_add_left (add_le_add hle hle) y.orderTop)
  generalize y.orderTop = s at *
  cases s with
  | top => exact le_top
  | coe v =>
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h'
    rw [WithTop.coe_le_coe]
    omega

private theorem Low.coeff_mul (hx : Low x 0) (hy : Low y 0) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (0,0)]
  · rintro ⟨u,v⟩ huv hn
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at huv
    have h₁ : 0 ≤ u := le_of_not_gt (fun h => huv.1 (Low.iff.mp hx _ h))
    have h₂ : 0 ≤ v := le_of_not_gt (fun h => huv.2.1 (Low.iff.mp hy _ h))
    have h₃ : u + v = 0 := huv.2.2
    exact (hn (Prod.ext (by change u = 0; omega) (by change v = 0; omega))).elim
  · intro h
    by_cases h₁ : x.coeff 0 = 0
    · exact mul_eq_zero_of_left h₁ _
    by_cases h₂ : y.coeff 0 = 0
    · exact mul_eq_zero_of_right _ h₂
    exact (h (Finset.mem_antidiagonal.mpr ⟨h₁, h₂, zero_add _⟩)).elim

end VIHZ

namespace VIHZ
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def ev (L : F →ₐ[k] HahnSeries ℤ k) (f : HahnSeries ℤ k)
    (j : ℤ) (x : F) : HahnSeries ℤ k := L x * f ^ j

variable {L : F →ₐ[k] HahnSeries ℤ k} {f : HahnSeries ℤ k} {j : ℤ}

private theorem ev_add {x y : F} : ev L f j (x+y) = ev L f j x + ev L f j y := by
  rw [ev, ev, ev, map_add, add_mul]

private theorem ev_neg {x : F} : ev L f j (-x) = -ev L f j x := by
  rw [ev, ev, map_neg, neg_mul]

private theorem ev_smul {x : F} {t : k} : ev L f j (t • x) = t • ev L f j x := by
  rw [ev, ev, Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc]
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    Algebra.algebraMap_self_apply, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul]

private theorem ev_mul (hf : f ≠ 0) (a b : ℤ) (x y : F) :
    ev L f (a+b) (x*y) = ev L f a x * ev L f b y := by
  rw [ev, ev, ev, map_mul, zpow_add₀ hf, mul_mul_mul_comm]

private theorem ev_sq3 (hf : f ≠ 0) (x : F) :
    ev L f 6 (x^2) = ev L f 3 x * ev L f 3 x := by
  rw [pow_two]
  exact ev_mul hf 3 3 x x

private theorem ev_pole (hf : f ≠ 0) (x y : F) :
    ev L f 6 (x^2*y) = ev L f (-2) x * ev L f (-2) x * ev L f 10 y := by
  rw [pow_two, ← ev_mul hf, ← ev_mul hf]
  rfl

private theorem ev_E (hf : f ≠ 0) (E b U d : F) (T : k) :
    ev L f 3 (E + b*U + T • d) =
    ev L f 3 E + ev L f (-2) b * ev L f 5 U + T • ev L f 3 d := by
  rw [ev_add, ev_add, ev_smul, ← ev_mul hf]
  rfl

private theorem low_d {a : ℤ} (ha : 0 ≤ a) (hf : f ≠ 0) {b i h d : F}
    (hb : Low (ev L f (-2) b) (-a)) (hi : Low (ev L f 10 i) 0)
    (hh : Low (ev L f 6 h) 0) (he : h = b^2*i + d^2) : Low (ev L f 3 d) (-a) := by
  rw [he, ev_add, ev_pole hf, ev_sq3 hf] at hh
  apply Low.sqrt
  have hp : Low (ev L f (-2) b * ev L f (-2) b * ev L f 10 i) (-a + -a) :=
    ((hb.mul hb).mul hi).weaken (by omega)
  have hs := (hh.weaken (b := -a + -a) (by omega)).sub hp
  rw [add_sub_cancel_left] at hs
  exact hs

private theorem e_identity [CharP F 2] {b d i h E U : F} {T : k}
    (hh : h = b^2*i + d^2) (he : E + b*U + T • d = 0) :
    b^2 * (U^2 + T^2 • i) = E^2 + T^2 • h := by
  have he' : E = b*U + T • d := by
    rw [add_assoc] at he
    exact (eq_neg_of_add_eq_zero_left he).trans (CharTwo.neg_eq _)
  rw [he', CharTwo.add_sq, hh]
  simp only [Algebra.smul_def, map_pow, mul_pow, mul_add]
  rw [add_assoc, ← add_assoc ((algebraMap k F) T ^ 2 * d ^ 2)]
  rw [add_comm ((algebraMap k F) T ^ 2 * d ^ 2), add_assoc,
    CharTwo.add_self_eq_zero, add_zero, mul_left_comm (b^2)]

private theorem force [CharP F 2] {i U : F} {T : k}
    (hi : ∀ z : F, z^2 ≠ i) (h : U^2 + T^2 • i = 0) : U = 0 ∧ T = 0 := by
  by_cases ht : T = 0
  · rw [ht, zero_pow (by decide : (2:ℕ) ≠ 0), zero_smul, add_zero] at h
    exact ⟨sq_eq_zero_iff.mp h, ht⟩
  have ht' : algebraMap k F T ≠ 0 :=
    fun h₀ => ht ((algebraMap k F).injective (h₀.trans (map_zero _).symm))
  rw [Algebra.smul_def, map_pow] at h
  have he : U^2 = algebraMap k F T ^ 2 * i :=
    (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply (hi (U / algebraMap k F T) _).elim
  rw [div_pow, div_eq_iff (pow_ne_zero _ ht'), he, mul_comm]

end VIHZ
open VIHZ in

set_option maxHeartbeats 500000 in
private theorem viZeros : (by
  classical
  exact
    ∀ (k F X : Type) [Field k] [CharP k 2] [IsAlgClosed k] [Field F] [Algebra k F]
      (n m : ℕ) (p : Fin m → X) (S : Finset X) (b i h d : F)
      (mult : X → ℕ) (loc : X → F →ₐ[k] HahnSeries ℤ k)
      (fr : X → HahnSeries ℤ k) (r : ℕ → ℕ)
      (V : ∀ j : ℕ, (Fin (r j) → k) →ₗ[k] F),
      let cf := fun q (j : ℤ) x (t : ℤ) => (loc q x * fr q ^ j).coeff t
      let ge := fun q j x (a : ℤ) => ∀ t : ℤ, (t < a → cf q j x t = 0)
      let P := ∑ q ∈ S, mult q
      let reg := fun j x => ∀ q : X, ge q j x 0
      2 ≤ n → 63 * n ≤ m → Function.Injective p →
      (∀ q, (q ∈ S ↔ 0 < mult q)) →
      (∀ v, p v ∉ S) → 5 * n < P → P ≤ 6 * n →
      (∀ q, fr q ≠ 0 ∧ ge q (-2) b (-(mult q : ℤ)) ∧
        (0 < mult q → cf q (-2) b (-(mult q : ℤ)) ≠ 0)) →
      reg 10 i → reg 6 h → h = b ^ 2 * i + d ^ 2 →
      (∀ z : F, z ^ 2 ≠ i) →
      (∀ j : ℕ, r j ≤ j * n + 1 ∧ Function.Injective (V j) ∧
        (∀ x, reg (j : ℤ) (V j x))) →
      (∀ (j : ℕ) (a : ℤ) (x : F), (x ≠ 0 →
        (∀ q, ge q j x (-(a * (mult q : ℤ)))) →
        ((((Finset.univ : Finset (Fin m)).filter
          (fun v => cf (p v) j x 0 = 0)).card : ℤ) ≤ (j : ℤ) * n + a * P))) →
      let val := fun (j : ℕ) x v => cf (p v) (j : ℤ) (V j x) 0
      let s := fun v => cf (p v) 10 i 0
      let t := fun v => cf (p v) (-2) b 0
      let u := fun v => cf (p v) 3 d 0
      (∀ (A : Fin (r 1) → k), A ≠ 0 →
        (Finset.univ.filter fun v => val 1 A v = 0).card ≤ 18*n) ∧
      (∀ (A : Fin (r 9) → k) (G : Fin (r 8) → k) (U : Fin (r 5) → k)
           (E : Fin (r 3) → k) (T : k),
        (A ≠ 0 ∨ G ≠ 0 ∨ U ≠ 0 ∨ E ≠ 0 ∨ T ≠ 0) →
        (Finset.univ.filter fun v => val 9 A v = 0 ∧
          -val 8 G v + u v * val 5 U v + T * t v * s v = 0 ∧
          val 3 E v + t v * val 5 U v + T * u v = 0).card ≤ 18*n) ∧
      (∀ (A : Fin (r 18) → k) (H : Fin (r 6) → k) (U : Fin (r 10) → k),
        (A ≠ 0 ∨ H ≠ 0 ∨ U ≠ 0) →
        (Finset.univ.filter fun v => val 18 A v = 0 ∧
          val 6 H v + t v ^ 2 * val 10 U v = 0).card ≤ 18*n)) := by
  classical
  intro k F X _ _ _ _ _ n m p S b i h d mult loc fr r V cf ge P reg hn _ _ hS hpts hP hP'
    hb hi hh hdef hins hV hcount val s t u
  let _ : CharP F 2 := charP_of_injective_algebraMap (algebraMap k F).injective 2
  have vr (j : ℕ) (x : Fin (r j) → k) (q : X) :
      Low (ev (loc q) (fr q) j (V j x)) 0 := Low.iff.mpr ((hV j).2.2 x q)
  have vzero (j : ℕ) (x : Fin (r j) → k) (hx : V j x = 0) : x = 0 :=
    (hV j).2.1 (hx.trans (map_zero _).symm)
  have ri (q : X) : Low (ev (loc q) (fr q) 10 i) 0 := Low.iff.mpr (hi q)
  have rh (q : X) : Low (ev (loc q) (fr q) 6 h) 0 := Low.iff.mpr (hh q)
  have rb (q : X) : Low (ev (loc q) (fr q) (-2) b) (-(mult q : ℤ)) :=
    Low.iff.mpr (hb q).2.1
  have rd (q : X) : Low (ev (loc q) (fr q) 3 d) (-(mult q : ℤ)) :=
    low_d (by omega) (hb q).1 (rb q) (ri q) (rh q) hdef
  have rbv (v : Fin m) : Low (ev (loc (p v)) (fr (p v)) (-2) b) 0 := by
    have hv : mult (p v) = 0 := Nat.eq_zero_of_not_pos (fun he => hpts v ((hS _).mpr he))
    simpa only [hv, Nat.cast_zero, neg_zero] using rb (p v)
  have small (j : ℕ) (a : ℤ) (x : F) (hx : x ≠ 0)
      (hr : ∀ q, Low (ev (loc q) (fr q) j x) (-(a * (mult q : ℤ))))
      (hj : (j : ℤ) * n + a * P ≤ 18 * (n : ℤ))
      (Z : Finset (Fin m)) (hz : ∀ v ∈ Z, cf (p v) j x 0 = 0) :
      Z.card ≤ 18*n := by
    have hle := (hcount j a x hx (fun q => Low.iff.mp (hr q))).trans hj
    have hsub : Z ⊆ Finset.univ.filter (fun v => cf (p v) j x 0 = 0) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hz v hv⟩
    exact (Finset.card_le_card hsub).trans (by exact_mod_cast hle)
  have regular (j : ℕ) (hj : j ≤ 18) (x : Fin (r j) → k) (hx : x ≠ 0)
      (Z : Finset (Fin m)) (hz : ∀ v ∈ Z, val j x v = 0) : Z.card ≤ 18*n := by
    refine small j 0 (V j x) (fun h0 => hx (vzero j x h0)) ?_ ?_ Z hz
    · intro q
      rw [zero_mul, neg_zero]
      exact vr j x q
    · rw [zero_mul, add_zero]
      exact_mod_cast Nat.mul_le_mul_right n hj
  have kill (x : F) (rx : ∀ q, Low (ev (loc q) (fr q) 10 x) 0)
      (hx : ∀ q, Low (ev (loc q) (fr q) 6 (b^2*x)) 0) : x = 0 := by
    by_contra hne
    have hr (q : X) : Low (ev (loc q) (fr q) 10 x) (-((-2 : ℤ) * (mult q : ℤ))) := by
      by_cases hq : 0 < mult q
      · have hq' := hx q
        rw [ev_pole (hb q).1] at hq'
        exact (hq'.cancel (a := (mult q : ℤ)) ((hb q).2.2 hq)).weaken (by omega)
      · exact (rx q).weaken (by omega)
    have hle := hcount 10 (-2) x hne (fun q => Low.iff.mp (hr q))
    norm_num only [Nat.cast_ofNat] at hle
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    exact regular 1 (by decide) A hA _ (fun _ hv => (Finset.mem_filter.mp hv).2)
  · intro A G U E T hne
    by_cases hA : A = 0
    case neg =>
      apply regular 9 (by decide) A hA
      exact fun _ hv => (Finset.mem_filter.mp hv).2.1
    by_cases he : V 3 E + b * V 5 U + T • d = 0
    · have heq : (V 5 U)^2 + T^2 • i = 0 := by
        refine kill _ ?_ ?_
        · intro q
          have hs : ev (loc q) (fr q) 10 ((V 5 U)^2) =
              ev (loc q) (fr q) 5 (V 5 U) * ev (loc q) (fr q) 5 (V 5 U) := by
            rw [pow_two]
            exact ev_mul (hb q).1 5 5 _ _
          rw [ev_add, ev_smul, hs]
          exact ((vr 5 U q).mul (vr 5 U q)).add ((ri q).smul _)
        · intro q
          rw [e_identity hdef he, ev_add, ev_sq3 (hb q).1, ev_smul]
          exact ((vr 3 E q).mul (vr 3 E q)).add ((rh q).smul _)
      obtain ⟨hvu, ht⟩ := force hins heq
      have hu := vzero 5 U hvu
      have hE := vzero 3 E (by simpa only [hvu, ht, mul_zero, zero_smul, add_zero] using he)
      have hG : G ≠ 0 := by
        rcases hne with hh' | hh' | hh' | hh' | hh'
        · contradiction
        · exact hh'
        · contradiction
        · contradiction
        · contradiction
      apply regular 8 (by decide) G hG
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2.2.1
      have hz : val 5 U v = 0 := by simp [val, cf, hvu]
      simpa only [ht, hz, mul_zero, zero_mul, add_zero, neg_eq_zero] using hv'
    · apply small 3 1 (V 3 E + b * V 5 U + T • d) he
      · intro q
        rw [Nat.cast_ofNat, ev_E (hb q).1, one_mul]
        apply Low.add _ ((rd q).smul _)
        exact ((vr 3 E q).weaken (by omega)).add
          (((rb q).mul (vr 5 U q)).weaken (by omega))
      · norm_num
        omega
      · intro v hv
        change (ev (loc (p v)) (fr (p v)) 3 (V 3 E + b * V 5 U + T • d)).coeff 0 = 0
        have h5 : Low (ev (loc (p v)) (fr (p v)) 5 (V 5 U)) 0 := vr 5 U (p v)
        rw [ev_E (hb _).1, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_smul,
          smul_eq_mul, (rbv v).coeff_mul h5]
        exact (Finset.mem_filter.mp hv).2.2.2
  · intro A H U hne
    by_cases hA : A = 0
    case neg =>
      apply regular 18 (by decide) A hA
      exact fun _ hv => (Finset.mem_filter.mp hv).2.1
    have hx : V 6 H + b^2 * V 10 U ≠ 0 := by
      intro he
      have hvu : V 10 U = 0 := by
        apply kill _ (vr 10 U)
        intro q
        rw [eq_neg_of_add_eq_zero_right he, ev_neg]
        exact (vr 6 H q).neg
      have hu := vzero 10 U hvu
      have hH := vzero 6 H (by simpa only [hvu, mul_zero, add_zero] using he)
      exact hne.elim (fun ha => ha hA) (fun h' => h'.elim (fun h₁ => h₁ hH) (fun h₂ => h₂ hu))
    apply small 6 2 (V 6 H + b^2 * V 10 U) hx
    · intro q
      rw [Nat.cast_ofNat, ev_add, ev_pole (hb q).1]
      exact ((vr 6 H q).weaken (by omega)).add
        ((((rb q).mul (rb q)).mul (vr 10 U q)).weaken (by omega))
    · norm_num
      omega
    · intro v hv
      change (ev (loc (p v)) (fr (p v)) 6 (V 6 H + b^2 * V 10 U)).coeff 0 = 0
      have hb2 : Low (ev (loc (p v)) (fr (p v)) (-2) b * ev (loc (p v)) (fr (p v)) (-2) b) 0 :=
        (rbv v).mul (rbv v)
      have h10 : Low (ev (loc (p v)) (fr (p v)) 10 (V 10 U)) 0 := vr 10 U (p v)
      rw [ev_add, ev_pole (hb _).1, HahnSeries.coeff_add, hb2.coeff_mul h10,
        (rbv v).coeff_mul (rbv v), ← pow_two]
      exact (Finset.mem_filter.mp hv).2.2


private theorem viOr {k I : Type} [Field k] [Fintype I] {d : ℕ} {s t : (I → k) → Prop}
    (hs : viDesc d s) (ht : viDesc d t) : viDesc d (fun y => s y ∨ t y) := by
  classical
  obtain ⟨F,hF,hFK⟩ := hs
  obtain ⟨G,hG,hGK⟩ := ht
  refine ⟨{p | ∃ a ∈ F, ∃ b ∈ G, p = a*b},?_,?_⟩
  · intro y
    dsimp only
    rw [hF,hG]
    constructor
    · rintro (h|h) _ ⟨a,ha,b,hb,rfl⟩
      · rw [map_mul, h a ha, zero_mul]
      · rw [map_mul, h b hb, mul_zero]
    · intro h
      by_cases hf : ∀ f ∈ F, MvPolynomial.eval y f = 0
      · exact Or.inl hf
      push Not at hf
      obtain ⟨f,hf,hn⟩ := hf
      right
      intro g hg
      have h0 := h _ ⟨f,hf,g,hg,rfl⟩
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hn
  · intro K _ _ y h
    by_cases hf : ∀ f ∈ F, MvPolynomial.aeval y f = 0
    · exact hFK K y hf
    push Not at hf
    obtain ⟨f,hf,hn⟩ := hf
    apply hGK K y
    intro g hg
    have h0 := h _ ⟨f,hf,g,hg,rfl⟩
    rw [map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hn


theorem Conjectures.LanglandsBridges.VerticalInterpolationExceptionalSet : (by
  classical
  exact
    ∀ (k F X : Type) [Field k] [CharP k 2] [IsAlgClosed k] [Field F] [Algebra k F]
      (n m : ℕ) (p : Fin m → X) (S : Finset X) (b i h d : F)
      (mult : X → ℕ) (loc : X → F →ₐ[k] HahnSeries ℤ k)
      (fr : X → HahnSeries ℤ k) (r : ℕ → ℕ)
      (V : ∀ j : ℕ, (Fin (r j) → k) →ₗ[k] F),
      let cf := fun q (j : ℤ) x (t : ℤ) => (loc q x * fr q ^ j).coeff t
      let ge := fun q j x (a : ℤ) => ∀ t : ℤ, (t < a → cf q j x t = 0)
      let P := ∑ q ∈ S, mult q
      let reg := fun j x => ∀ q : X, ge q j x 0
      2 ≤ n → 63 * n ≤ m → Function.Injective p →
      (∀ q, (q ∈ S ↔ 0 < mult q)) →
      (∀ v, p v ∉ S) → 5 * n < P → P ≤ 6 * n →
      (∀ q, fr q ≠ 0 ∧ ge q (-2) b (-(mult q : ℤ)) ∧
        (0 < mult q → cf q (-2) b (-(mult q : ℤ)) ≠ 0)) →
      reg 10 i → reg 6 h → h = b ^ 2 * i + d ^ 2 →
      (∀ z : F, z ^ 2 ≠ i) →
      (∀ j : ℕ, r j ≤ j * n + 1 ∧ Function.Injective (V j) ∧
        (∀ x, reg (j : ℤ) (V j x))) →
      (∀ (j : ℕ) (a : ℤ) (x : F), (x ≠ 0 →
        (∀ q, ge q j x (-(a * (mult q : ℤ)))) →
        ((((Finset.univ : Finset (Fin m)).filter
          (fun v => cf (p v) j x 0 = 0)).card : ℤ) ≤ (j : ℤ) * n + a * P))) →
      let val := fun (j : ℕ) x v => cf (p v) (j : ℤ) (V j x) 0
      let s := fun v => cf (p v) 10 i 0
      let t := fun v => cf (p v) (-2) b 0
      let u := fun v => cf (p v) 3 d 0
      let I := Fin 2 × Fin m
      let bad := fun y : I → k =>
        (∃ (A : Fin (r 1) → k) (T : k), (A ≠ 0 ∨ T ≠ 0) ∧
          ∀ v, val 1 A v + T * y (0,v) = 0) ∨
        (∃ (A : Fin (r 9) → k) (G : Fin (r 8) → k) (U : Fin (r 5) → k)
           (E : Fin (r 3) → k) (T : k),
          (A ≠ 0 ∨ G ≠ 0 ∨ U ≠ 0 ∨ E ≠ 0 ∨ T ≠ 0) ∧
          ∀ v, val 9 A v + (-val 8 G v + u v * val 5 U v + T * t v * s v) * y (0,v) +
            (val 3 E v + t v * val 5 U v + T * u v) * y (1,v) = 0) ∨
        (∃ (A : Fin (r 18) → k) (H : Fin (r 6) → k) (U : Fin (r 10) → k),
          (A ≠ 0 ∨ H ≠ 0 ∨ U ≠ 0) ∧
          ∀ v, val 18 A v + (y (1,v) ^ 2 + s v * y (0,v) ^ 2) *
            (val 6 H v + t v ^ 2 * val 10 U v) = 0)
      let L : Ideal (MvPolynomial I k) :=
        ⨅ y : {y : I → k // bad y}, RingHom.ker (MvPolynomial.eval y.val)
      (∀ y, (bad y ↔ ∀ f ∈ L, MvPolynomial.eval y f = 0)) ∧
      ringKrullDim (MvPolynomial I k ⧸ L) ≤
        (↑((m + 62 * n - 1 : ℕ) : ENat) : WithBot ENat)) := by

  classical
  intro k F X _ _ _ _ _ n m p S b i h d mult loc fr r V cf ge P reg
    hn hm hp hS hpS hP hP' hb hi hh hhi hsq hr hzero val s t u I bad L
  obtain ⟨hz₁,hz₂,hz₃⟩ := viZeros k F X n m p S b i h d mult loc fr r V
    hn hm hp hS hpS hP hP' hb hi hh hhi hsq hr hzero
  let f := fun (j : ℕ) => (show (Fin (r j) → k) →ₗ[k] (Fin m → k) from
    { toFun := val j
      map_add' := by
        intro x y
        ext v
        simp [val, cf, map_add, add_mul]
      map_smul' := by
        intro c x
        ext v
        change ((loc (p v)) (V j (c • x)) * fr (p v) ^ (j : ℤ)).coeff 0 =
          c * ((loc (p v)) (V j x) * fr (p v) ^ (j : ℤ)).coeff 0
        rw [map_smul, Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc]
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
          Algebra.algebraMap_self_apply, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] })
  let D := m + 62 * n - 1
  have rb (j : ℕ) : r j ≤ j*n + 1 := (hr j).1
  apply viDim
  change viDesc D bad
  unfold bad
  refine viOr ?_ (viOr ?_ ?_)
  · let W := (Fin (r 1) → k) × k
    let A : W →ₗ[k] (Fin m → k) := (f 1).comp (LinearMap.fst k (Fin (r 1) → k) k)
    let B : W →ₗ[k] (Fin m → k) :=
      { toFun := fun x _ => x.2
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hcard : m + 18*n + Module.finrank k W ≤ D := by
      simp [W, Module.finrank_prod]
      have := rb 1
      unfold D
      omega
    have hz (x : W) (hx : x ≠ 0) : (Finset.univ.filter fun j =>
        A x j = 0 ∧ B x j = 0 ∧ (0 : (Fin m → k)) j = 0).card ≤ 18*n := by
      by_cases h : x.2 = 0
      · have hnz : x.1 ≠ 0 := fun h' => hx (Prod.ext h' h)
        exact (Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ h => h.1))).trans (hz₁ x.1 hnz)
      · simp [B,h]
    have H := viMat (e := 1) (by decide) A B 0 hcard hz
    convert! H using 1
    funext y
    apply propext
    simp [W, A, B, f, Prod.exists, ne_eq, Prod.mk_eq_zero, imp_iff_not_or]

  · let W := (Fin (r 9) → k) × (Fin (r 8) → k) × (Fin (r 5) → k) × (Fin (r 3) → k) × k
    let A : W →ₗ[k] (Fin m → k) :=
      { toFun := fun x => f 9 x.1
        map_add' := by intros; simp [W]
        map_smul' := by intros; simp [W] }
    let B : W →ₗ[k] (Fin m → k) :=
      { toFun := fun x v => -f 8 x.2.1 v + u v * f 5 x.2.2.1 v + x.2.2.2.2 * t v * s v
        map_add' := by intros; ext; simp [W]; ring
        map_smul' := by intros; ext; simp [W]; ring }
    let C : W →ₗ[k] (Fin m → k) :=
      { toFun := fun x v => f 3 x.2.2.2.1 v + t v * f 5 x.2.2.1 v + x.2.2.2.2 * u v
        map_add' := by intros; ext; simp [W]; ring
        map_smul' := by intros; ext; simp [W]; ring }
    have hcard : m + 18*n + Module.finrank k W ≤ D := by
      simp [W, Module.finrank_prod]
      have := rb 9
      have h8 := rb 8
      have h5 := rb 5
      have h3 := rb 3
      unfold D
      omega
    have hz (x : W) (hx : x ≠ 0) : (Finset.univ.filter fun j =>
        A x j = 0 ∧ B x j = 0 ∧ C x j = 0).card ≤ 18*n := by
      rcases x with ⟨a,g,o,e,z⟩
      exact hz₂ a g o e z (by contrapose! hx; exact Prod.ext hx.1 (Prod.ext hx.2.1
        (Prod.ext hx.2.2.1 (Prod.ext hx.2.2.2.1 hx.2.2.2.2))))
    have H := viMat (e := 1) (by decide) A B C hcard hz
    convert! H using 1
    funext y
    apply propext
    simp [W,A,B,C,f,Prod.exists, ne_eq, Prod.mk_eq_zero, imp_iff_not_or]

  · let W := (Fin (r 18) → k) × (Fin (r 6) → k) × (Fin (r 10) → k)
    let A : W →ₗ[k] (Fin m → k) :=
      { toFun := fun x => f 18 x.1
        map_add' := by intros; simp [W]
        map_smul' := by intros; simp [W] }
    let C : W →ₗ[k] (Fin m → k) :=
      { toFun := fun x v => f 6 x.2.1 v + t v ^ 2 * f 10 x.2.2 v
        map_add' := by intros; ext; simp [W]; ring
        map_smul' := by intros; ext; simp [W]; ring }
    let B : W →ₗ[k] (Fin m → k) :=
      { toFun := fun x v => s v * C x v
        map_add' := by intros; ext; simp [mul_add]
        map_smul' := by intros; ext; simp [W]; ring }
    have hcard : m + 18*n + Module.finrank k W ≤ D := by
      simp [W, Module.finrank_prod]
      have := rb 18
      have h6 := rb 6
      have h10 := rb 10
      unfold D
      omega
    have hz (x : W) (hx : x ≠ 0) : (Finset.univ.filter fun j =>
        A x j = 0 ∧ B x j = 0 ∧ C x j = 0).card ≤ 18*n := by
      rcases x with ⟨a,h',o⟩
      have hh' := hz₃ a h' o (by contrapose! hx; exact Prod.ext hx.1 (Prod.ext hx.2.1 hx.2.2))
      refine le_trans (Finset.card_le_card ?_) hh'
      intro v hv'
      obtain ⟨h₁,h₂,_,h₃⟩ := Finset.mem_filter.mp hv'
      exact Finset.mem_filter.mpr ⟨h₁,h₂,h₃⟩
    have H := viMat (e := 2) (by decide) A B C hcard hz
    convert! H using 1
    funext y
    apply propext
    simp [W,A,B,C,f,Prod.exists, ne_eq, Prod.mk_eq_zero, imp_iff_not_or]
    refine exists_congr fun a => exists_congr fun h' => exists_congr fun o => and_congr_right
      fun _ => forall_congr' fun v => ?_
    ring_nf
