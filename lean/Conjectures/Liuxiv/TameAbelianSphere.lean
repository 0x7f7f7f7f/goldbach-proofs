import Mathlib

private lemma complex_hasEnoughRootsOfUnity (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

private lemma submodule_eq_top_of_closed {W S J : Type} [Fintype W] [Nonempty W]
    (q : S → ℕ) (r : S → Equiv.Perm W) (z : S → W → ℂ) (lam : J → W → ℂ)
    (hq : ∀ s, 1 < q s)
    (hr : ∀ s w, r s (r s w) = w ∧ r s w ≠ w)
    (htrans : ∀ x y : W, Relation.ReflTransGen (fun a b => ∃ s, r s a = b) x y)
    (hz : ∀ s w, ‖z s w‖ = 1 ∧ z s w ≠ 1 ∧ z s (r s w) * z s w = 1)
    (hsep : ∀ a b : W, a ≠ b → ∃ j, lam j a ≠ lam j b)
    (U : Submodule ℂ (W → ℂ))
    (hD : ∀ f ∈ U, ∀ j, (fun w => lam j w * f w) ∈ U)
    (hH : ∀ f ∈ U, ∀ s, (fun w => (q s : ℂ) * f w +
      ((q s : ℂ) - z s w) / (1 - z s w) * (f (r s w) - f w)) ∈ U)
    (hne : ∃ f ∈ U, f ≠ 0) : U = ⊤ := by
  classical
  have hmul_poly : ∀ (u : W) (f : W → ℂ), f ∈ U → f u ≠ 0 →
      Pi.single u (1 : ℂ) ∈ U := by
    intro u f hf hfu
    have hstep : ∀ (T : Finset W), u ∉ T →
        ∃ g ∈ U, g u ≠ 0 ∧ ∀ w ∈ T, g w = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨f, hf, hfu, by simp⟩
      | @insert a T ha ih =>
        intro huT
        have hua : u ≠ a := fun h => huT (h ▸ Finset.mem_insert_self a T)
        have huT' : u ∉ T := fun h => huT (Finset.mem_insert_of_mem h)
        obtain ⟨g, hgU, hgu, hgT⟩ := ih huT'
        obtain ⟨j, hj⟩ := hsep u a hua
        let g' : W → ℂ := (fun w => lam j w * g w) - lam j a • g
        have hg'U : g' ∈ U := U.sub_mem (hD g hgU j) (U.smul_mem _ hgU)
        refine ⟨g', hg'U, ?_, ?_⟩
        · have : g' u = (lam j u - lam j a) * g u := by
            simp [g', sub_mul]
          rw [this]
          exact mul_ne_zero (sub_ne_zero.mpr hj) hgu
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwT
          · simp [g']
          · simp [g', hgT w hwT]
    obtain ⟨g, hgU, hgu, hg0⟩ := hstep (Finset.univ.erase u) (Finset.notMem_erase u _)
    have hscale : (g u)⁻¹ • g = Pi.single u (1 : ℂ) := by
      ext w
      by_cases hw : w = u
      · subst hw
        simp [inv_mul_cancel₀ hgu]
      · have hmem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
        simp [hg0 w hmem, Pi.single_eq_of_ne hw]
    rw [← hscale]
    exact U.smul_mem _ hgU
  obtain ⟨f0, hf0U, hf0ne⟩ := hne
  have hex_w0 : ∃ w0 : W, f0 w0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0ne (funext h)
  obtain ⟨w0, hw0⟩ := hex_w0
  have hsingle0 : Pi.single w0 (1 : ℂ) ∈ U := hmul_poly w0 f0 hf0U hw0
  have hsingle_step : ∀ s w, Pi.single w (1 : ℂ) ∈ U → Pi.single (r s w) (1 : ℂ) ∈ U := by
    intro s w hwU
    have hHmem := hH (Pi.single w (1 : ℂ)) hwU s
    have hval : ((fun x => (q s : ℂ) * (Pi.single w (1 : ℂ) : W → ℂ) x +
        ((q s : ℂ) - z s x) / (1 - z s x) *
          ((Pi.single w (1 : ℂ) : W → ℂ) (r s x) - (Pi.single w (1 : ℂ) : W → ℂ) x)) (r s w)) ≠ 0 := by
      have hne_rw : r s w ≠ w := (hr s w).2
      have hrr : r s (r s w) = w := (hr s w).1
      dsimp only
      rw [Pi.single_eq_of_ne hne_rw, hrr, Pi.single_eq_same]
      simp only [mul_zero, zero_add, sub_zero, mul_one]
      have hnum : (q s : ℂ) - z s (r s w) ≠ 0 := by
        intro h0
        have hzeq : z s (r s w) = (q s : ℂ) := (sub_eq_zero.mp h0).symm
        have hnorm : ‖z s (r s w)‖ = (q s : ℝ) := by rw [hzeq]; simp
        have h1 : ‖z s (r s w)‖ = 1 := (hz s (r s w)).1
        have hq1 : (1 : ℝ) < (q s : ℝ) := by exact_mod_cast hq s
        linarith
      have hden : 1 - z s (r s w) ≠ 0 := sub_ne_zero.mpr (hz s (r s w)).2.1.symm
      exact div_ne_zero hnum hden
    exact hmul_poly (r s w) _ hHmem hval
  have hsingle_all : ∀ w : W, Pi.single w (1 : ℂ) ∈ U := by
    intro w
    have hpath := htrans w0 w
    induction hpath with
    | refl => exact hsingle0
    | @tail b c _ hbc ih =>
      obtain ⟨s, rfl⟩ := hbc
      exact hsingle_step s b ih
  rw [eq_top_iff]
  intro f _
  have hf_eq : f = ∑ w : W, f w • Pi.single w (1 : ℂ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf_eq]
  exact U.sum_mem fun w _ => U.smul_mem (f w) (hsingle_all w)

theorem Conjectures.Liuxiv.TameAbelianSphere : (∀ (K A S W J V : Type) [Group K] [Fintype K] [CommGroup A] [Fintype A]
    [Fintype W] [Nonempty W] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ K V) (ab : K →* A)
    (B : Subgroup K) (P : S → Subgroup K) [∀ s, Fintype (P s)]
    (tests : Set K) (d : ℕ),
    Function.Surjective ab →
    let Z := tests ∪ (Subgroup.center K : Set K)
    let D0 := Subgroup.closure (ab '' Z)
    let invisible := {τ : K →* ℂˣ | (∀ x ∈ ab.ker, τ x = 1) ∧ ∀ x ∈ Z, τ x = 1}
    invisible.Finite ∧ invisible.ncard * Nat.card D0 = Fintype.card A ∧
    (∀ τ ∈ invisible, ∃! χ : A →* ℂˣ, χ.comp ab = τ) ∧
    ∀ χ : A →* ℂˣ, Nat.Coprime d (Fintype.card A) →
    (∀ a : A, a ^ d ∈ D0) →
    (∀ k ∈ tests, χ (ab k) = 1) →
    (∀ k ∈ Subgroup.center K, χ (ab k) = 1) →
    (∀ s, B ≤ P s) → B ⊔ (⨆ s, P s) = ⊤ →
    ∀ (q : S → ℕ) (r : S → Equiv.Perm W) (z : S → W → ℂ) (lam : J → W → ℂ),
      (∀ s, 1 < q s) → (∀ s w, r s (r s w) = w ∧ r s w ≠ w) →
      (∀ x y : W, Relation.ReflTransGen (fun a b => ∃ s, r s a = b) x y) →
      (∀ s w, ‖z s w‖ = 1 ∧ z s w ≠ 1 ∧ z s (r s w) * z s w = 1) →
      (∀ a b : W, a ≠ b → ∃ j, lam j a ≠ lam j b) →
      let D := fun j (f : W → ℂ) w => lam j w * f w
      let H := fun s (f : W → ℂ) w => (q s : ℂ) * f w +
        ((q s : ℂ) - z s w) / (1 - z s w) * (f (r s w) - f w)
      let X := {v : V | ∀ b ∈ B, π b v = (χ (ab b)).val • v}
      let avg := fun s (v : V) =>
        (Fintype.card (P s) : ℂ)⁻¹ • ∑ k : P s, ((χ (ab k.val))⁻¹).val • π k.val v
      ∀ (M : Submodule ℂ (W → ℂ)) (L : (W → ℂ) →ₗ[ℂ] V)
        (Y : J → Module.End ℂ V),
        (∀ f ∈ M, ∀ j, D j f ∈ M ∧ L (D j f) = Y j (L f)) →
        (∀ f ∈ M, ∀ s, H s f ∈ M ∧
          L (H s f) + L f = ((q s : ℂ) + 1) • avg s (L f)) →
        L '' (M : Set (W → ℂ)) = X → (∃ v ∈ X, v ≠ 0) →
        χ = 1 ∧ M = ⊤ ∧ Function.Injective L ∧
          L (fun _ => 1) ≠ 0 ∧
          {v : V | ∀ k : K, π k v = v} =
            {v : V | ∃ c : ℂ, v = c • L (fun _ => 1)}) := by
  classical
  intro K A S W J V _ _ _ _ _ _ _ _ π ab B P _ tests d hab
  dsimp only
  set Z : Set K := tests ∪ (Subgroup.center K : Set K)
  set D0 : Subgroup A := Subgroup.closure (ab '' Z)
  set invisible : Set (K →* ℂˣ) := {τ : K →* ℂˣ | (∀ x ∈ ab.ker, τ x = 1) ∧ ∀ x ∈ Z, τ x = 1}
  have hfactor : ∀ τ ∈ invisible, ∃! χ : A →* ℂˣ, χ.comp ab = τ := by
    intro τ hτ
    have hker : ab.ker ≤ τ.ker := fun x hx => hτ.1 x hx
    let φ : (K ⧸ ab.ker) →* ℂˣ := QuotientGroup.lift ab.ker τ hker
    let e : (K ⧸ ab.ker) ≃* A := QuotientGroup.quotientKerEquivOfSurjective ab hab
    let χ : A →* ℂˣ := φ.comp e.symm.toMonoidHom
    refine ⟨χ, ?_, ?_⟩
    · ext x
      simp only [MonoidHom.comp_apply, χ, φ, e, MulEquiv.coe_toMonoidHom]
      have hmk : e (QuotientGroup.mk x) = ab x := rfl
      rw [← hmk, MulEquiv.symm_apply_apply]
      rfl
    · intro χ' hχ'
      apply MonoidHom.ext
      intro a
      obtain ⟨x, rfl⟩ := hab a
      have h1 : χ' (ab x) = τ x := congrFun (congrArg DFunLike.coe hχ') x
      have h2 : χ (ab x) = τ x := by
        simp only [χ, φ, e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        have hmk : e (QuotientGroup.mk x) = ab x := rfl
        rw [← hmk, MulEquiv.symm_apply_apply]
        rfl
      rw [h1, h2]
  let pull : ((A ⧸ D0) →* ℂˣ) → invisible := fun ψ =>
    ⟨(ψ.comp (QuotientGroup.mk' D0)).comp ab,
      ⟨fun x hx => by
          have hx1 : ab x = 1 := hx
          simp [hx1],
        fun x hx => by
          have hxD : ab x ∈ D0 := Subgroup.subset_closure ⟨x, hx, rfl⟩
          simp [(QuotientGroup.eq_one_iff (ab x)).mpr hxD]⟩⟩
  have hpull_bij : Function.Bijective pull := by
    constructor
    · intro ψ1 ψ2 h
      have hval : ((ψ1.comp (QuotientGroup.mk' D0)).comp ab) =
          ((ψ2.comp (QuotientGroup.mk' D0)).comp ab) := congrArg Subtype.val h
      apply MonoidHom.ext
      intro qx
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective D0 qx
      obtain ⟨x, rfl⟩ := hab a
      exact congrFun (congrArg DFunLike.coe hval) x
    · rintro ⟨τ, hτ⟩
      obtain ⟨χ, hχ_eq, _⟩ := hfactor τ hτ
      have hD0_le : D0 ≤ χ.ker := by
        rw [Subgroup.closure_le]
        rintro _ ⟨x, hxZ, rfl⟩
        show χ (ab x) = 1
        have h1 : χ (ab x) = τ x := by
          simpa using congrFun (congrArg DFunLike.coe hχ_eq) x
        rw [h1]
        exact hτ.2 x hxZ
      refine ⟨QuotientGroup.lift D0 χ hD0_le, ?_⟩
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      exact congrFun (congrArg DFunLike.coe hχ_eq) x
  haveI : NeZero (Monoid.exponent (A ⧸ D0)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (A ⧸ D0)) :=
    complex_hasEnoughRootsOfUnity _
  have hdual_equiv : Nonempty (((A ⧸ D0) →* ℂˣ) ≃* (A ⧸ D0)) :=
    CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (A ⧸ D0) ℂ
  haveI : Finite ((A ⧸ D0) →* ℂˣ) := Finite.of_equiv _ hdual_equiv.some.symm.toEquiv
  have hfin_inv : invisible.Finite := by
    haveI : Finite invisible := Finite.of_equiv _ (Equiv.ofBijective pull hpull_bij)
    exact Set.toFinite invisible
  have hcard_inv : invisible.ncard * Nat.card D0 = Fintype.card A := by
    have heq_card : invisible.ncard = Nat.card ((A ⧸ D0) →* ℂˣ) := by
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_congr (Equiv.ofBijective pull hpull_bij)).symm
    rw [heq_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (A ⧸ D0) ℂ,
      ← D0.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card]
  refine ⟨hfin_inv, hcard_inv, hfactor, ?_⟩
  intro χ hcop hpow htests hcent hBP hgen q r z lam hq hr htrans hz hsep
  intro M L Y hDM hHM hLMX hXne
  have hχD0 : ∀ a ∈ D0, χ a = 1 := by
    intro a ha
    refine Subgroup.closure_induction ?_ (map_one χ)
      (fun x y _ _ hx hy => by rw [map_mul, hx, hy, one_mul])
      (fun x _ hx => by rw [map_inv, hx, inv_one]) ha
    rintro _ ⟨k, hkZ, rfl⟩
    rcases hkZ with hkt | hkc
    · exact htests k hkt
    · exact hcent k hkc
  have hχ1 : χ = 1 := by
    apply MonoidHom.ext
    intro a
    have hd1 : χ a ^ d = 1 := by
      rw [← map_pow]
      exact hχD0 (a ^ d) (hpow a)
    have hA1 : χ a ^ Fintype.card A = 1 := by
      rw [← map_pow, pow_card_eq_one (x := a), map_one]
    have hord_dvd_d : orderOf (χ a) ∣ d := orderOf_dvd_of_pow_eq_one hd1
    have hord_dvd_A : orderOf (χ a) ∣ Fintype.card A := orderOf_dvd_of_pow_eq_one hA1
    have hord_eq1 : orderOf (χ a) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop hord_dvd_d hord_dvd_A
    exact orderOf_eq_one_iff.mp hord_eq1
  have hM_ne : ∃ f ∈ M, f ≠ 0 := by
    obtain ⟨v, hvX, hvne⟩ := hXne
    rw [← hLMX] at hvX
    obtain ⟨f, hfM, rfl⟩ := hvX
    exact ⟨f, hfM, fun h0 => hvne (by simp [h0])⟩
  have hM_top : M = ⊤ :=
    submodule_eq_top_of_closed q r z lam hq hr htrans hz hsep M
      (fun f hf j => (hDM f hf j).1)
      (fun f hf s => (hHM f hf s).1) hM_ne
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker_ne
    have hker_ex : ∃ f ∈ LinearMap.ker L, f ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hker_ne
      rw [eq_bot_iff]
      intro f hf
      exact hall f hf
    have hker_top : LinearMap.ker L = ⊤ :=
      submodule_eq_top_of_closed q r z lam hq hr htrans hz hsep (LinearMap.ker L)
        (fun f hf j => by
          have hfM : f ∈ M := by rw [hM_top]; trivial
          have hLD := (hDM f hfM j).2
          rw [LinearMap.mem_ker] at hf ⊢
          rw [hLD, hf, map_zero])
        (fun f hf s => by
          have hfM : f ∈ M := by rw [hM_top]; trivial
          have hLH := (hHM f hfM s).2
          rw [LinearMap.mem_ker] at hf ⊢
          rw [hf] at hLH
          simp only [add_zero, map_zero, smul_zero, Finset.sum_const_zero] at hLH
          exact hLH)
        hker_ex
    obtain ⟨v, hvX, hvne⟩ := hXne
    rw [← hLMX] at hvX
    obtain ⟨f, _, rfl⟩ := hvX
    have h0 : L f = 0 := by
      rw [← LinearMap.mem_ker, hker_top]
      trivial
    exact hvne h0
  have hL1_ne : L (fun _ => 1) ≠ 0 := by
    intro h0
    have h10 : (fun _ : W => (1 : ℂ)) = 0 := hL_inj (by rw [h0, map_zero])
    obtain ⟨w0⟩ := ‹Nonempty W›
    exact one_ne_zero (congrFun h10 w0)
  have havg_eq : ∀ s (v : V),
      ((Fintype.card (P s) : ℂ)⁻¹ • ∑ k : P s, ((χ (ab k.val))⁻¹).val • π k.val v) =
        (Fintype.card (P s) : ℂ)⁻¹ • ∑ k : P s, π k.val v := by
    intro s v
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hχ1]
  have hL1_inv : ∀ k : K, π k (L (fun _ => 1)) = L (fun _ => 1) := by
    let stab : Subgroup K :=
      { carrier := {k : K | π k (L (fun _ => 1)) = L (fun _ => 1)}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change π (a * b) (L (fun _ => 1)) = L (fun _ => 1)
          rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          change π a⁻¹ (L (fun _ => 1)) = L (fun _ => 1)
          have := congrArg (π a⁻¹) ha
          simpa [← Module.End.mul_apply, ← map_mul] using this.symm }
    have hB_le : B ≤ stab := by
      intro b hb
      have hmemX : L (fun _ => 1) ∈ {v : V | ∀ b ∈ B, π b v = (χ (ab b)).val • v} := by
        rw [← hLMX]
        exact ⟨fun _ => 1, by rw [hM_top]; trivial, rfl⟩
      have hb1 := hmemX b hb
      show π b (L (fun _ => 1)) = L (fun _ => 1)
      simpa [hχ1] using hb1
    have hP_le : ∀ s, P s ≤ stab := by
      intro s p hp
      have h1M : (fun _ : W => (1 : ℂ)) ∈ M := by rw [hM_top]; trivial
      have hLH := (hHM (fun _ => 1) h1M s).2
      have hH1 : (fun w : W => (q s : ℂ) * (1 : ℂ) +
          ((q s : ℂ) - z s w) / (1 - z s w) * ((1 : ℂ) - 1)) = (q s : ℂ) • (fun _ : W => (1 : ℂ)) := by
        ext w; simp
      rw [hH1, map_smul, havg_eq] at hLH
      have hadd : (q s : ℂ) • L (fun _ => 1) + L (fun _ => 1) = ((q s : ℂ) + 1) • L (fun _ => 1) := by
        rw [add_smul, one_smul]
      rw [hadd] at hLH
      have hqs1_ne : (q s : ℂ) + 1 ≠ 0 := by
        have : (1 : ℝ) < (q s : ℝ) := by exact_mod_cast hq s
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        linarith
      have havg1 : (Fintype.card (P s) : ℂ)⁻¹ • ∑ k : P s, π k.val (L (fun _ => 1)) =
          L (fun _ => 1) := (smul_right_injective V hqs1_ne hLH).symm
      show π p (L (fun _ => 1)) = L (fun _ => 1)
      rw [← havg1, map_smul, map_sum]
      congr 1
      let p' : P s := ⟨p, hp⟩
      have hbij : Function.Bijective (fun k : P s => p' * k) :=
        (Equiv.mulLeft p').bijective
      refine (Fintype.sum_bijective (fun k : P s => p' * k) hbij _ _ ?_).symm.symm
      intro k
      simp [p', map_mul]
    have htop : stab = ⊤ := by
      rw [eq_top_iff, ← hgen]
      exact sup_le hB_le (iSup_le hP_le)
    intro k
    have : k ∈ stab := by rw [htop]; trivial
    exact this
  refine ⟨hχ1, hM_top, hL_inj, hL1_ne, ?_⟩
  ext v
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hvinv
    have hvX : v ∈ {v : V | ∀ b ∈ B, π b v = (χ (ab b)).val • v} := by
      intro b _
      simp [hχ1, hvinv b]
    rw [← hLMX] at hvX
    obtain ⟨f, hfM, rfl⟩ := hvX
    have hf_step : ∀ s w, f (r s w) = f w := by
      intro s w
      have hLH := (hHM f hfM s).2
      rw [havg_eq] at hLH
      have havgv : (Fintype.card (P s) : ℂ)⁻¹ • ∑ k : P s, π k.val (L f) = L f := by
        have hsum : ∑ k : P s, π k.val (L f) = ∑ _k : P s, L f :=
          Finset.sum_congr rfl fun k _ => hvinv k.val
        rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        have hcard_ne : (Fintype.card (P s) : ℂ) ≠ 0 := by
          haveI : Nonempty (P s) := ⟨⟨1, (P s).one_mem⟩⟩
          exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [inv_mul_cancel₀ hcard_ne, one_smul]
      rw [havgv, add_smul, one_smul] at hLH
      have hLHeq : L (fun w => (q s : ℂ) * f w +
          ((q s : ℂ) - z s w) / (1 - z s w) * (f (r s w) - f w)) =
          L ((q s : ℂ) • f) := by
        rw [map_smul]
        exact add_right_cancel hLH
      have hHeq := hL_inj hLHeq
      have hpt := congrFun hHeq w
      simp only [Pi.smul_apply, smul_eq_mul] at hpt
      have hzero : ((q s : ℂ) - z s w) / (1 - z s w) * (f (r s w) - f w) = 0 := by
        linear_combination hpt
      have hcoef : ((q s : ℂ) - z s w) / (1 - z s w) ≠ 0 := by
        have hnum : (q s : ℂ) - z s w ≠ 0 := by
          intro h0
          have hzeq : z s w = (q s : ℂ) := (sub_eq_zero.mp h0).symm
          have hnorm : ‖z s w‖ = (q s : ℝ) := by rw [hzeq]; simp
          have h1 : ‖z s w‖ = 1 := (hz s w).1
          have hq1 : (1 : ℝ) < (q s : ℝ) := by exact_mod_cast hq s
          linarith
        have hden : 1 - z s w ≠ 0 := sub_ne_zero.mpr (hz s w).2.1.symm
        exact div_ne_zero hnum hden
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcoef)
    obtain ⟨w0⟩ := ‹Nonempty W›
    have hf_const : f = f w0 • (fun _ : W => (1 : ℂ)) := by
      ext w
      have hpath := htrans w0 w
      have hfw : f w = f w0 := by
        induction hpath with
        | refl => rfl
        | @tail b c _ hbc ih =>
          obtain ⟨s, rfl⟩ := hbc
          rw [hf_step s b, ih]
      simp [hfw]
    refine ⟨f w0, ?_⟩
    conv_lhs => rw [hf_const, map_smul]
  · rintro ⟨c, rfl⟩ k
    rw [map_smul, hL1_inv k]
