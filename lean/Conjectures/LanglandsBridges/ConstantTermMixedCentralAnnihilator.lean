import Mathlib

open scoped BigOperators

private lemma mixed_annihilator_aux :
    ∀ (n : ℕ) (B : Type) [CommRing B] [Algebra ℂ B]
      (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
      [FiniteDimensional ℂ M] {Λ : Type} [Group Λ] (t : Λ →* Bˣ),
      Module.finrank ℂ M = n →
      ∃ χ : Fin n → (Λ →* ℂˣ), ∀ (a : Fin n → Λ) (m : M),
        (∏ i, ((t (a i)).val - algebraMap ℂ B (χ i (a i)).val)) • m = 0 := by
  intro n
  induction n with
  | zero =>
    intro B _ _ M _ _ _ _ _ Λ _ t hrank
    haveI : Subsingleton M := (Module.finrank_zero_iff (R := ℂ) (M := M)).mp hrank
    refine ⟨Fin.elim0, fun a m => ?_⟩
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro B _ _ M _ _ _ _ _ Λ _ t hrank
    classical
    have hpos : 0 < Module.finrank ℂ M := by omega
    let S : Set ℕ := {d | ∃ N : Submodule B M, N ≠ ⊥ ∧ Module.finrank ℂ N = d}
    have hSne : S.Nonempty := ⟨Module.finrank ℂ M, ⊤, by
      intro h
      haveI : Subsingleton M := subsingleton_iff_forall_eq 0 |>.mpr fun x => by
        have hx : x ∈ (⊥ : Submodule B M) := h ▸ Submodule.mem_top
        simpa using hx
      have : Module.finrank ℂ M = 0 := Module.finrank_zero_of_subsingleton
      omega, by
      exact (Submodule.topEquiv (R := ℂ) (M := M)).finrank_eq⟩
    let d := Nat.find hSne
    obtain ⟨N, hNne, hNd⟩ := Nat.find_spec hSne
    have hmin : ∀ N' : Submodule B M, N' ≠ ⊥ → N' ≤ N → N' = N := by
      intro N' hN'ne hle
      have hge : d ≤ Module.finrank ℂ N' := Nat.find_min' hSne ⟨N', hN'ne, rfl⟩
      have hle_rank : Module.finrank ℂ N' ≤ Module.finrank ℂ N :=
        Submodule.finrank_mono (show N'.restrictScalars ℂ ≤ N.restrictScalars ℂ from hle)
      have heq_rank : Module.finrank ℂ N' = Module.finrank ℂ N := by omega
      have hrest : N'.restrictScalars ℂ = N.restrictScalars ℂ :=
        Submodule.eq_of_le_of_finrank_eq hle heq_rank
      ext x
      exact SetLike.ext_iff.mp hrest x
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNne
    have hspan_eq : Submodule.span B ({x} : Set M) = N := by
      refine hmin _ ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxN))
      intro h
      exact hx0 (by
        have : x ∈ (⊥ : Submodule B M) := h ▸ Submodule.subset_span (Set.mem_singleton x)
        simpa using this)
    let 𝔪 : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B M x)
    have h𝔪_kill : ∀ b ∈ 𝔪, ∀ y ∈ N, b • y = 0 := by
      intro b hb y hy
      rw [← hspan_eq, Submodule.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      calc b • (r • x) = r • (b • x) := smul_comm b r x
        _ = 0 := by
          have hb0 : b • x = 0 := hb
          rw [hb0, smul_zero]
    haveI : 𝔪.IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨?_, fun J b hle hb𝔪 hbJ => ?_⟩
      · intro h1
        have : (1 : B) • x = 0 := h1
        exact hx0 (by simpa using this)
      · have hbx0 : b • x ≠ 0 := hb𝔪
        have hspan_bx : Submodule.span B ({b • x} : Set M) = N := by
          refine hmin _ ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (N.smul_mem b hxN)))
          intro h
          exact hbx0 (by
            have : b • x ∈ (⊥ : Submodule B M) := h ▸ Submodule.subset_span (Set.mem_singleton _)
            simpa using this)
        have hx_in : x ∈ Submodule.span B ({b • x} : Set M) := hspan_bx.symm ▸ hxN
        rw [Submodule.mem_span_singleton] at hx_in
        obtain ⟨s, hs⟩ := hx_in
        have h1_sub : 1 - s * b ∈ 𝔪 := by
          change (1 - s * b) • x = 0
          rw [sub_smul, one_smul, mul_smul, hs, sub_self]
        have h1_J : (1 : B) ∈ J := by
          have hsb : s * b ∈ J := J.mul_mem_left s hbJ
          have hsub : (1 - s * b) - (-(s * b)) ∈ J := J.sub_mem (hle h1_sub) (J.neg_mem hsb)
          have h1eq : (1 - s * b) - (-(s * b)) = 1 := by ring
          rwa [h1eq] at hsub
        exact h1_J
    letI : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let f : (B ⧸ 𝔪) →ₗ[ℂ] M :=
      { toFun := fun q => Quotient.liftOn' q (fun b => b • x) (fun a b hab => by
          have hsub : -a + b ∈ 𝔪 := QuotientAddGroup.leftRel_apply.mp hab
          have h0 : (-a + b) • x = 0 := hsub
          have h1 : (a - b) • x = 0 := by
            rw [show a - b = -(-a + b) by ring, neg_smul, h0, neg_zero]
          exact sub_eq_zero.mp (by simpa [sub_smul] using h1))
        map_add' := fun p q => by
          induction p using Quotient.inductionOn' with | _ a =>
          induction q using Quotient.inductionOn' with | _ b =>
          exact add_smul a b x
        map_smul' := fun c q => by
          induction q using Quotient.inductionOn' with | _ a =>
          change (c • a) • x = c • (a • x)
          rw [smul_assoc] }
    have hf_inj : Function.Injective f := by
      intro p q hpq
      induction p using Quotient.inductionOn' with | _ a =>
      induction q using Quotient.inductionOn' with | _ b =>
      have h0 : (a - b) • x = 0 := by
        simpa [f, sub_smul] using sub_eq_zero.mpr hpq
      exact Ideal.Quotient.eq.mpr h0
    have : FiniteDimensional ℂ (B ⧸ 𝔪) := FiniteDimensional.of_injective f hf_inj
    have hbij : Function.Bijective (Algebra.ofId ℂ (B ⧸ 𝔪)) := by
      refine ⟨(algebraMap ℂ (B ⧸ 𝔪)).injective, fun z => ?_⟩
      have h_int : IsIntegral ℂ z := Algebra.IsIntegral.isIntegral z
      have hpos_deg : (minpoly ℂ z).degree ≠ 0 := (minpoly.degree_pos h_int).ne'
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly ℂ z) hpos_deg
      have hdvd : Polynomial.X - Polynomial.C r ∣ minpoly ℂ z := Polynomial.dvd_iff_isRoot.mpr hr
      have hirr : Irreducible (minpoly ℂ z) := minpoly.irreducible h_int
      have hnu : ¬IsUnit (Polynomial.X - Polynomial.C r) := fun hu => by
        have hdeg0 : (Polynomial.X - Polynomial.C r).degree = 0 := Polynomial.degree_eq_zero_of_isUnit hu
        rw [Polynomial.degree_X_sub_C] at hdeg0
        exact one_ne_zero hdeg0
      obtain ⟨c, hc⟩ := hdvd
      have hc_unit : IsUnit c := (hirr.isUnit_or_isUnit hc).resolve_left hnu
      have hcz : Polynomial.aeval z c ≠ 0 := by
        obtain ⟨u, rfl⟩ := hc_unit
        exact (u.map (Polynomial.aeval z).toRingHom.toMonoidHom).ne_zero
      have hmul0 : (z - algebraMap ℂ (B ⧸ 𝔪) r) * Polynomial.aeval z c = 0 := by
        have h := minpoly.aeval ℂ z
        rw [hc, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h
        exact h
      exact ⟨r, (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hcz)).symm⟩
    let e : ℂ ≃ₐ[ℂ] (B ⧸ 𝔪) := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ 𝔪)) hbij
    let φ : B →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ 𝔪)
    have hφ_kill : ∀ (b : B) (y : M), y ∈ N → (b - algebraMap ℂ B (φ b)) • y = 0 := by
      intro b y hy
      refine h𝔪_kill _ ?_ y hy
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [map_sub]
      change Ideal.Quotient.mk 𝔪 b - algebraMap B (B ⧸ 𝔪) (algebraMap ℂ B (φ b)) = 0
      rw [← IsScalarTower.algebraMap_apply ℂ B (B ⧸ 𝔪)]
      have h1 : algebraMap ℂ (B ⧸ 𝔪) (φ b) = Ideal.Quotient.mk 𝔪 b := by
        change e (e.symm (Ideal.Quotient.mk 𝔪 b)) = Ideal.Quotient.mk 𝔪 b
        exact e.apply_symm_apply _
      rw [h1, sub_self]
    have hN_rank : Module.finrank ℂ N = 1 := by
      let fN : (B ⧸ 𝔪) →ₗ[ℂ] N :=
        { toFun := fun q => ⟨f q, by
            induction q using Quotient.inductionOn' with | _ b =>
            exact N.smul_mem b hxN⟩
          map_add' := fun p q => Subtype.ext (f.map_add p q)
          map_smul' := fun c q => Subtype.ext (f.map_smul c q) }
      have hfN_inj : Function.Injective fN := fun p q h => hf_inj (congrArg Subtype.val h)
      have hsurj : Function.Surjective fN := by
        rintro ⟨y, hy⟩
        rw [← hspan_eq, Submodule.mem_span_singleton] at hy
        obtain ⟨b, rfl⟩ := hy
        exact ⟨Ideal.Quotient.mk 𝔪 b, rfl⟩
      have heqv : (B ⧸ 𝔪) ≃ₗ[ℂ] N := LinearEquiv.ofBijective fN ⟨hfN_inj, hsurj⟩
      rw [← heqv.finrank_eq, ← e.toLinearEquiv.finrank_eq, Module.finrank_self]
    have hQ_rank : Module.finrank ℂ (M ⧸ N) = k := by
      have hadd := Submodule.finrank_quotient_add_finrank (N.restrictScalars ℂ)
      have heq_q : Module.finrank ℂ (M ⧸ N) = Module.finrank ℂ (M ⧸ N.restrictScalars ℂ) := by
        let qeq : (M ⧸ N) ≃ₗ[ℂ] (M ⧸ N.restrictScalars ℂ) :=
          { toFun := fun q => Quotient.liftOn' q (fun m => Submodule.Quotient.mk m) (fun a b hab => by
              rw [Submodule.Quotient.eq]
              have hsub : -a + b ∈ N := QuotientAddGroup.leftRel_apply.mp hab
              have : a - b = -(-a + b) := by abel
              rw [this]
              exact N.neg_mem hsub)
            invFun := fun q => Quotient.liftOn' q (fun m => Submodule.Quotient.mk m) (fun a b hab => by
              rw [Submodule.Quotient.eq]
              have hsub : -a + b ∈ N := QuotientAddGroup.leftRel_apply.mp hab
              have : a - b = -(-a + b) := by abel
              rw [this]
              exact N.neg_mem hsub)
            left_inv := fun q => by
              induction q using Quotient.inductionOn' with | _ m => rfl
            right_inv := fun q => by
              induction q using Quotient.inductionOn' with | _ m => rfl
            map_add' := fun p q => by
              induction p using Quotient.inductionOn' with | _ a =>
              induction q using Quotient.inductionOn' with | _ b => rfl
            map_smul' := fun c q => by
              induction q using Quotient.inductionOn' with | _ m => rfl }
        exact qeq.finrank_eq
      rw [heq_q]
      change Module.finrank ℂ N = 1 at hN_rank
      have hNr : Module.finrank ℂ (N.restrictScalars ℂ) = 1 := hN_rank
      omega
    obtain ⟨χ', hχ'⟩ := ih B (M ⧸ N) t hQ_rank
    let χ₀ : Λ →* ℂˣ := (Units.map φ.toRingHom.toMonoidHom).comp t
    refine ⟨Fin.cons χ₀ χ', fun a m => ?_⟩
    rw [Fin.prod_univ_succ]
    have hmem : (∏ j : Fin k, ((t (a j.succ)).val - algebraMap ℂ B (χ' j (a j.succ)).val)) • m ∈ N := by
      have hq : (∏ j : Fin k, ((t (a j.succ)).val - algebraMap ℂ B (χ' j (a j.succ)).val)) •
          (Submodule.Quotient.mk m : M ⧸ N) = 0 := hχ' (fun j => a j.succ) (Submodule.Quotient.mk m)
      have hq' : (Submodule.Quotient.mk
          ((∏ j : Fin k, ((t (a j.succ)).val - algebraMap ℂ B (χ' j (a j.succ)).val)) • m) : M ⧸ N) = 0 := by
        simpa using hq
      exact (Submodule.Quotient.mk_eq_zero N).mp hq'
    rw [mul_smul]
    have hφ_t : φ (t (a 0)).val = (χ₀ (a 0)).val := rfl
    simpa [Fin.cons_zero, Fin.cons_succ, hφ_t] using hφ_kill (t (a 0)).val _ hmem

theorem Conjectures.LanglandsBridges.ConstantTermMixedCentralAnnihilator : (by
  classical
  exact
    ∀ (R A Λ : Type) [CommRing R] [Algebra ℂ R]
      [CommRing A] [Algebra ℂ A] [Algebra R A] [IsScalarTower ℂ R A]
      [Module.Finite R A] [Group Λ] (I : Ideal R) (t : Λ →* Aˣ),
      FiniteDimensional ℂ (R ⧸ I) →
      let J := Ideal.map (algebraMap R A) I
      let n := Module.finrank ℂ (A ⧸ J)
      FiniteDimensional ℂ (A ⧸ J) ∧
        ∃ χ : Fin n → (Λ →* ℂˣ), ∀ a : Fin n → Λ,
          (∏ i, ((t (a i)).val - algebraMap ℂ A (χ i (a i)).val)) ∈ J) := by
  classical
  intro R A Λ _ _ _ _ _ _ _ _ I t hRI J n
  letI : Algebra (R ⧸ I) (A ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  haveI : IsScalarTower R (R ⧸ I) (A ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsScalarTower ℂ (R ⧸ I) (A ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change Ideal.Quotient.mk J (algebraMap ℂ A c) =
        algebraMap (R ⧸ I) (A ⧸ J) (Ideal.Quotient.mk I (algebraMap ℂ R c))
      rw [IsScalarTower.algebraMap_apply ℂ R A c]
      rfl
  have : Module.Finite R (A ⧸ J) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ R J).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Module.Finite (R ⧸ I) (A ⧸ J) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ I) (A ⧸ J)
  haveI hAJ : FiniteDimensional ℂ (A ⧸ J) := Module.Finite.trans (R ⧸ I) (A ⧸ J)
  refine ⟨hAJ, ?_⟩
  let q : A →ₐ[ℂ] (A ⧸ J) := Ideal.Quotient.mkₐ ℂ J
  let t' : Λ →* (A ⧸ J)ˣ := (Units.map q.toRingHom.toMonoidHom).comp t
  obtain ⟨χ, hχ⟩ := mixed_annihilator_aux n (A ⧸ J) (A ⧸ J) t' rfl
  refine ⟨χ, fun a => ?_⟩
  have h0 : (∏ i, ((t' (a i)).val - algebraMap ℂ (A ⧸ J) (χ i (a i)).val)) = 0 := by
    simpa [smul_eq_mul, mul_one] using hχ a 1
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hq_prod : Ideal.Quotient.mk J (∏ i, ((t (a i)).val - algebraMap ℂ A (χ i (a i)).val)) =
      ∏ i, ((t' (a i)).val - algebraMap ℂ (A ⧸ J) (χ i (a i)).val) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub]
    rfl
  rw [hq_prod, h0]
