import Mathlib

theorem Conjectures.LanglandsBridges.V210Part5FiniteGeometricOrbitDescent : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K] [Algebra k K]
      (A : Type) [CommRing A] [Algebra k A] (S : Set (A →ₐ[k] K)),
      S.Finite →
      (∀ σ : K ≃ₐ[k] K, ∀ x ∈ S, σ.toAlgHom.comp x ∈ S) →
      ∃! T : Set (A →ₐ[k] k), T.Finite ∧
        S = (fun x => (Algebra.ofId k K).comp x) '' T) := by
  classical
  intro k K _ _ _ _ _ A _ _ S hS hσ
  have hki : Infinite k := IsAlgClosed.instInfinite
  have hinj : Function.Injective (algebraMap k K) := (algebraMap k K).injective
  have trans : ∀ α : K, Transcendental k α → ∀ c : k, ∃ σ : K ≃ₐ[k] K, σ α = α + algebraMap k K c := by
    intro α hα c
    have h1 : AlgebraicIndepOn k id ({α} : Set K) :=
      (algebraicIndependent_singleton_iff (⟨α, rfl⟩ : ({α} : Set K))).mpr hα
    obtain ⟨t, ht, hv⟩ := exists_isTranscendenceBasis_superset h1
    let i0 : t := ⟨α, ht rfl⟩
    let sh : k → MvPolynomial t k →ₐ[k] MvPolynomial t k := fun c =>
      MvPolynomial.aeval fun i => if i = i0 then MvPolynomial.X i + MvPolynomial.C c else MvPolynomial.X i
    have hsh : ∀ c i, sh c (MvPolynomial.X i) = if i = i0 then MvPolynomial.X i + MvPolynomial.C c else MvPolynomial.X i :=
      fun c i => MvPolynomial.aeval_X _ _
    have hsC : ∀ c a, sh c (MvPolynomial.C a) = MvPolynomial.C a := fun c a => (sh c).commutes a
    have hc : ∀ a b : k, a + b = 0 → (sh a).comp (sh b) = AlgHom.id k _ := by
      intro a b hab
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, hsh, AlgHom.id_apply]
      by_cases hi : i = i0
      · rw [if_pos hi, map_add, hsh, if_pos hi, hsC, add_assoc, ← MvPolynomial.C_add, hab, MvPolynomial.C_0]
        abel
      · rw [if_neg hi, hsh, if_neg hi]
    let φ : MvPolynomial t k ≃ₐ[k] MvPolynomial t k :=
      AlgEquiv.ofAlgHom (sh c) (sh (-c)) (hc _ _ (add_neg_cancel c)) (hc _ _ (neg_add_cancel c))
    let D := Algebra.adjoin k (Set.range (Subtype.val : t → K))
    let ev : MvPolynomial t k ≃ₐ[k] D := hv.1.aevalEquiv
    have hev : ∀ p, algebraMap D K (ev p) = MvPolynomial.aeval (Subtype.val : t → K) p := hv.1.algebraMap_aevalEquiv
    let e : D ≃ₐ[k] D := (ev.symm.trans φ).trans ev
    have hal : Algebra.IsAlgebraic D K := hv.isAlgebraic
    have hcl : IsAlgClosure D K := ⟨inferInstance, hal⟩
    let σ : K ≃+* K := IsAlgClosure.equivOfEquiv K K e.toRingEquiv
    have hσ1 : ∀ s : D, σ (algebraMap D K s) = algebraMap D K (e s) := fun s =>
      IsAlgClosure.equivOfEquiv_algebraMap K K e.toRingEquiv s
    refine ⟨AlgEquiv.ofRingEquiv (f := σ) fun r => ?_, ?_⟩
    · have h2 := hσ1 (algebraMap k D r)
      rw [e.commutes] at h2
      exact h2
    · change σ α = _
      have h2 : algebraMap D K (ev (MvPolynomial.X i0)) = α := by rw [hev, MvPolynomial.aeval_X]
      have h3 := hσ1 (ev (MvPolynomial.X i0))
      have h4 : e (ev (MvPolynomial.X i0)) = ev (MvPolynomial.X i0 + MvPolynomial.C c) := by
        change ev (sh c (ev.symm (ev (MvPolynomial.X i0)))) = _
        rw [AlgEquiv.symm_apply_apply, hsh, if_pos rfl]
      rw [h4, h2, hev, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h3
      exact h3
  have hmem : ∀ x ∈ S, ∀ a, x a ∈ (Algebra.ofId k K).range := by
    intro x hx a
    have halg : IsAlgebraic k (x a) := by
      by_contra htr
      have h1 : (Set.range fun c : k => x a + algebraMap k K c).Finite := by
        refine (hS.image fun y => y a).subset ?_
        rintro _ ⟨c, rfl⟩
        obtain ⟨σ, hs⟩ := trans (x a) htr c
        exact ⟨σ.toAlgHom.comp x, hσ σ x hx, hs⟩
      exact Set.infinite_range_of_injective (fun c d h => hinj (add_left_cancel h)) h1
    have hint := halg.isIntegral
    have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k (x a) hd
    exact ⟨c, hc⟩
  have hcomp : Function.Injective fun y : A →ₐ[k] k => (Algebra.ofId k K).comp y := fun y z h =>
    AlgHom.ext fun a => hinj (AlgHom.congr_fun h a)
  have hsurj : ∀ x ∈ S, ∃ y : A →ₐ[k] k, (Algebra.ofId k K).comp y = x := by
    intro x hx
    let e := AlgEquiv.ofInjective (Algebra.ofId k K) hinj
    refine ⟨(e.symm : (Algebra.ofId k K).range →ₐ[k] k).comp (x.codRestrict _ (hmem x hx)), AlgHom.ext fun a => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x a, hmem x hx a⟩)
  have himg : S = (fun x => (Algebra.ofId k K).comp x) '' {y | (Algebra.ofId k K).comp y ∈ S} := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hsurj x hx
      exact ⟨y, by change _ ∈ S; rw [hy]; exact hx, hy⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  refine ⟨{y | (Algebra.ofId k K).comp y ∈ S}, ⟨hS.preimage hcomp.injOn, himg⟩, ?_⟩
  rintro T ⟨_, hT⟩
  exact hcomp.image_injective (hT.symm.trans himg)
