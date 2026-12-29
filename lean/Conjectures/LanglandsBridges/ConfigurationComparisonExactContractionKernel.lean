import Mathlib

theorem ckPolyIntertwine {W D : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup D] [Module ℂ D]
    (F : Module.End ℂ W) (G : Module.End ℂ D) (φ : W →ₗ[ℂ] D)
    (hφ : ∀ x, G (φ x) = φ (F x)) (p : Polynomial ℂ) :
    ∀ x, (Polynomial.aeval G p) (φ x) = φ ((Polynomial.aeval F p) x) := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a x
    simp [Polynomial.aeval_C, Module.algebraMap_end_apply]
  · intro p q hp hq x
    simp only [map_add, LinearMap.add_apply, hp, hq]
  · intro k a ih x
    have e : (Polynomial.C a * Polynomial.X ^ (k + 1) : Polynomial ℂ)
        = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul (Polynomial.aeval G), map_mul (Polynomial.aeval F), Polynomial.aeval_X,
      Polynomial.aeval_X, Module.End.mul_apply, Module.End.mul_apply, hφ, ih]

theorem ckRootProduct {W D L : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup L] [Module ℂ L]
    (F : Module.End ℂ W) (G : Module.End ℂ D) (face : D →ₗ[ℂ] L)
    (h6 : ∀ t, face t = 0 → face (G t) = 0)
    (h7 : ∀ (a : ℂ) x, x ≠ 0 → F x = a • x → ∀ t, G t = a • t → face t = 0 → t = 0) :
    ∀ s : Multiset ℂ, (∀ a ∈ s, ∃ x : W, x ≠ 0 ∧ F x = a • x) →
    ∀ t, face t = 0 →
      face (Polynomial.aeval G (s.map fun a => Polynomial.X - Polynomial.C a).prod t) = 0 ∧
      (Polynomial.aeval G (s.map fun a => Polynomial.X - Polynomial.C a).prod t = 0 → t = 0) := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ t ht
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, Module.End.one_apply]
    exact ⟨ht, id⟩
  | cons a s ih =>
    intro hs t ht
    obtain ⟨h1, h2⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) t ht
    obtain ⟨x, hx0, hx⟩ := hs a (Multiset.mem_cons.mpr (Or.inl rfl))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    generalize (s.map fun a => Polynomial.X - Polynomial.C a).prod = Q at h1 h2 ⊢
    rw [map_mul, Module.End.mul_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply]
    generalize (Polynomial.aeval G Q) t = s0 at h1 h2 ⊢
    refine ⟨?_, fun h => h2 (h7 a x hx0 hx s0 (sub_eq_zero.mp h) h1)⟩
    rw [map_sub, map_smul, h1, smul_zero, sub_zero]
    exact h6 _ h1

theorem ckDisjointSpectrum {W D L : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup L] [Module ℂ L]
    (F : Module.End ℂ W) (G : Module.End ℂ D) (face : D →ₗ[ℂ] L) (φ : W →ₗ[ℂ] D)
    (hφ : ∀ x, G (φ x) = φ (F x))
    (h6 : ∀ t, face t = 0 → face (G t) = 0)
    (h7 : ∀ (a : ℂ) x, x ≠ 0 → F x = a • x → ∀ t, G t = a • t → face t = 0 → t = 0)
    (x : W) (hx : face (φ x) = 0) : φ x = 0 := by
  have hint : IsIntegral ℂ F := Algebra.IsIntegral.isIntegral F
  have hmon : (minpoly ℂ F).Monic := minpoly.monic hint
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    IsAlgClosed.card_roots_eq_natDegree
  have hroots : ∀ a ∈ (minpoly ℂ F).roots, ∃ v : W, v ≠ 0 ∧ F v = a • v := by
    intro a ha
    have hr : (minpoly ℂ F).IsRoot a := (Polynomial.mem_roots (minpoly.ne_zero hint)).mp ha
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hr).exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  have hev := ckRootProduct F G face h6 h7 _ hroots (φ x) hx
  rw [hprod] at hev
  apply hev.2
  rw [ckPolyIntertwine F G φ hφ, minpoly.aeval, LinearMap.zero_apply, map_zero]

theorem Conjectures.LanglandsBridges.ConfigurationComparisonExactContractionKernel : (by
  classical
  exact
    ∀ (m b : ℕ) (A : Type) [Fintype A] (q : A → Matrix (Fin b) (Fin b) ℝ),
      let I := Fin m → Fin b
      let W := I → ℂ
      let V := fun n : ℕ => Fin n → ℂ
      let P := Equiv.Perm (Fin m)
      let sig := fun (σ : P) (f : W) (x : I) =>
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * f (x ∘ σ)
      let alt := fun f : W => ∀ σ : P, sig σ f = f
      let Pair := {p : Fin m × Fin m // p.1 < p.2}
      let rem := fun p : Pair => {t : Fin m // t ≠ p.val.1 ∧ t ≠ p.val.2} → Fin b
      let Test := (p : Pair) → A → rem p → ℂ
      let ctr := fun (f : W) (p : Pair) (a : A) (x : rem p) =>
        ∑ u : Fin b, ∑ v : Fin b, (q a u v : ℂ) *
          f (fun t => if h : t = p.val.1 then u else
            if h' : t = p.val.2 then v else x ⟨t,h,h'⟩)
      ∀ (n c d l : Bool → ℕ)
        (ext : ∀ i, V (n i) →ₗ[ℂ] V (c i))
        (res : ∀ i, V (c i) →ₗ[ℂ] V (d i))
        (pr : ∀ i, V (c i) →ₗ[ℂ] W)
        (sec : ∀ i, W →ₗ[ℂ] V (c i))
        (face : ∀ i, V (d i) →ₗ[ℂ] V (l i))
        (put : ∀ i, Test →ₗ[ℂ] V (l i))
        (F : Bool → Module.End ℂ W)
        (G : ∀ i, Module.End ℂ (V (d i)))
        (z y e : ℕ) (pair : V z →ₗ[ℂ] V (n true) →ₗ[ℂ] ℂ)
        (r : W →ₗ[ℂ] V z) (cmp : V (n false) →ₗ[ℂ] V z)
        (cmpU : V y →ₗ[ℂ] V e) (up : V y →ₗ[ℂ] V (n false))
        (act : P → Module.End ℂ (V (n false)))
        (tr : V (n false) →ₗ[ℂ] V y) (inc : V e →ₗ[ℂ] V z),
        let out := fun i => (pr i).comp (ext i)
        1 ≤ m →
        (∀ i, LinearMap.range (ext i) = LinearMap.ker (res i)) →
        (∀ i, Function.Injective (put i)) →
        (∀ i x, face i (res i x) = put i (ctr (pr i x))) →
        (∀ i x, pr i (sec i x) = x ∧ G i (res i (sec i x)) = res i (sec i (F i x))) →
        (∀ i x, (face i x = 0 → face i (G i x) = 0)) →
        (∀ i (a : ℂ) x, (x ≠ 0 → F i x = a • x →
          ∀ t, (G i t = a • t → face i t = 0 → t = 0))) →
        (∀ x, cmp x = r (out false x)) →
        (∀ x t, pair (r x) t = ∑ j, x j * out true t j) →
        Function.Injective inc →
        (∀ x, inc (cmpU x) = cmp (up x)) →
        (∀ σ x, out false (act σ x) = sig σ (out false x)) →
        (∀ x, alt (out false (up x))) →
        (∀ x, out false (up (tr x)) = ∑ σ : P, sig σ (out false x)) →
        (∀ i, (↑(LinearMap.range (out i)) : Set W) = {x | ctr x = 0}) ∧
        (∃ t : ↥(LinearMap.range cmp) ≃ₗ[ℂ] ↥(LinearMap.range (out false)),
          (∀ x, (t ⟨cmp x, x, rfl⟩).val = out false x) ∧
          ∀ σ x, (t ⟨cmp (act σ x), act σ x, rfl⟩).val = sig σ (t ⟨cmp x,x,rfl⟩).val) ∧
        ((↑(LinearMap.range ((out false).comp up)) : Set W) =
          {x | ctr x = 0 ∧ alt x}) ∧
        (∃ t : ↥(LinearMap.range cmpU) ≃ₗ[ℂ] ↥(LinearMap.range ((out false).comp up)),
          ∀ x, (t ⟨cmpU x, x, rfl⟩).val = out false (up x)) ∧
        ∀ (j : ℤ) (a₀ a₁ b₀ b₁ h₀ h₁ : ℕ)
          (v : V a₀ →ₗ[ℂ] V h₀) (w : V h₀ →ₗ[ℂ] V h₁) (u : V h₁ →ₗ[ℂ] V a₁)
          (a : V b₀ →ₗ[ℂ] V a₀) (p : V b₁ →ₗ[ℂ] V a₁) (f : V b₀ →ₗ[ℂ] V b₁),
          (j ≠ (m : ℤ) → (j < m → h₀ = 0) → ((m : ℤ) < j → h₁ = 0) →
            Function.Injective p → p.comp f = u.comp (w.comp (v.comp a)) →
            u.comp (w.comp v) = 0 ∧ f = 0)) := by
  intro m b A _ q I W V P sig alt Pair rem Test ctr n c d l ext res pr sec face put F G z y e
    pair r cmp cmpU up act tr inc out hm h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  -- the image of each `out i` is the joint kernel of the contractions
  have hK : ∀ i, (↑(LinearMap.range (out i)) : Set W) = {x | ctr x = 0} := by
    intro i
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, rfl⟩
      apply h3 i
      have h4' := h4 i (ext i y)
      have hy : res i (ext i y) = 0 := by
        have hm : ext i y ∈ LinearMap.ker (res i) := by rw [← h2 i]; exact ⟨y, rfl⟩
        exact hm
      rw [hy, map_zero] at h4'
      rw [map_zero]
      exact h4'.symm
    · intro hx
      have hφ : res i (sec i x) = 0 :=
        ckDisjointSpectrum (F i) (G i) (face i) ((res i).comp (sec i))
          (fun w => (h5 i w).2) (h6 i) (h7 i) x
          (by
            show face i (res i (sec i x)) = 0
            rw [h4, (h5 i x).1, hx, map_zero])
      have hm : sec i x ∈ LinearMap.range (ext i) := by rw [h2 i]; exact hφ
      obtain ⟨y, hy⟩ := hm
      exact ⟨y, by show pr i (ext i y) = x; rw [hy, (h5 i x).1]⟩
  -- the joint kernel is stable under complex conjugation (real cup matrices)
  have hconj : ∀ x : W, ctr x = 0 → ctr (fun j => (starRingEnd ℂ) (x j)) = 0 := by
    intro x hx
    funext p a w
    have hx' : ctr x p a w = 0 := congrFun (congrFun (congrFun hx p) a) w
    have e : ctr (fun j => (starRingEnd ℂ) (x j)) p a w = (starRingEnd ℂ) (ctr x p a w) := by
      simp only [ctr, map_sum, map_mul, Complex.conj_ofReal]
    simp only [e, hx', map_zero, Pi.zero_apply]
  -- `r` is injective on the image of `out false`
  have hr : ∀ x : V (n false), cmp x = 0 → out false x = 0 := by
    intro x hx
    have hyK : ctr (out false x) = 0 := by
      have hm : out false x ∈ (↑(LinearMap.range (out false)) : Set W) := ⟨x, rfl⟩
      rw [hK false] at hm
      exact hm
    have hmem : (fun j => (starRingEnd ℂ) (out false x j)) ∈
        (↑(LinearMap.range (out true)) : Set W) := by
      rw [hK true]
      exact hconj _ hyK
    obtain ⟨t, ht⟩ := hmem
    have h9' : pair (r (out false x)) t = ∑ j, out false x j * out true t j := h9 (out false x) t
    rw [← h8 x, hx, map_zero, LinearMap.zero_apply, ht] at h9'
    have hns : ∑ j, Complex.normSq (out false x j) = 0 := by
      have h9'' := h9'.symm
      simp only [Complex.mul_conj] at h9''
      exact_mod_cast h9''
    funext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hns j
      (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj
  have hker : LinearMap.ker cmp = LinearMap.ker (out false) := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · exact hr x
    · intro h
      rw [h8 x, h, map_zero]
  have hkerU : LinearMap.ker cmpU = LinearMap.ker ((out false).comp up) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro h
      apply hr (up x)
      rw [← h11 x, h, map_zero]
    · intro h
      apply h10
      rw [h11 x, map_zero, h8 (up x), h, map_zero]
  obtain ⟨t, ht⟩ : ∃ t : ↥(LinearMap.range cmp) ≃ₗ[ℂ] ↥(LinearMap.range (out false)),
      ∀ x, (t ⟨cmp x, x, rfl⟩).val = out false x := by
    refine ⟨(cmp.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
      (out false).quotKerEquivRange, ?_⟩
    intro x
    have e1 : (⟨cmp x, x, rfl⟩ : ↥(LinearMap.range cmp)) =
        cmp.quotKerEquivRange (Submodule.Quotient.mk x) := Subtype.ext rfl
    rw [e1]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivRange_apply_mk]
  obtain ⟨tU, htU⟩ : ∃ t : ↥(LinearMap.range cmpU) ≃ₗ[ℂ]
      ↥(LinearMap.range ((out false).comp up)),
      ∀ x, (t ⟨cmpU x, x, rfl⟩).val = out false (up x) := by
    refine ⟨(cmpU.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hkerU)).trans
      ((out false).comp up).quotKerEquivRange, ?_⟩
    intro x
    have e1 : (⟨cmpU x, x, rfl⟩ : ↥(LinearMap.range cmpU)) =
        cmpU.quotKerEquivRange (Submodule.Quotient.mk x) := Subtype.ext rfl
    rw [e1]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivRange_apply_mk, LinearMap.comp_apply]
  have hC3 : (↑(LinearMap.range ((out false).comp up)) : Set W) =
      {x | ctr x = 0 ∧ alt x} := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y0, rfl⟩
      refine ⟨?_, h13 y0⟩
      have hm : out false (up y0) ∈ (↑(LinearMap.range (out false)) : Set W) := ⟨up y0, rfl⟩
      rw [hK false] at hm
      exact hm
    · rintro ⟨hx1, hx2⟩
      have hm : x ∈ (↑(LinearMap.range (out false)) : Set W) := by
        rw [hK false]
        exact hx1
      obtain ⟨z0, hz0⟩ := hm
      have hN : ((Finset.univ : Finset P).card : ℂ) ≠ 0 := by
        exact_mod_cast (Finset.card_ne_zero.mpr Finset.univ_nonempty)
      refine ⟨(((Finset.univ : Finset P).card : ℂ)⁻¹) • tr z0, ?_⟩
      show (out false) (up ((((Finset.univ : Finset P).card : ℂ)⁻¹) • tr z0)) = x
      rw [map_smul, map_smul, h14 z0, hz0]
      have hs : ∑ σ : P, sig σ x = ∑ σ : P, x := Finset.sum_congr rfl (fun σ _ => hx2 σ)
      rw [hs, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN,
        one_smul]
  refine ⟨hK, ⟨t, ht, fun σ x => by rw [ht, ht, h12]⟩, hC3, ⟨tU, htU⟩, ?_⟩
  intro j a₀ a₁ b₀ b₁ h₀ h₁ v w u a p f hj hlt hgt hp hcomp
  have hzero : u.comp (w.comp v) = 0 := by
    rcases lt_or_gt_of_ne hj with hl | hg
    · have h0 := hlt hl
      apply LinearMap.ext
      intro x
      have hv : v x = 0 := by
        funext k
        exact absurd k.isLt (by omega)
      simp [hv]
    · have h0 := hgt hg
      apply LinearMap.ext
      intro x
      have hv : w (v x) = 0 := by
        funext k
        exact absurd k.isLt (by omega)
      simp [hv]
  refine ⟨hzero, ?_⟩
  apply LinearMap.ext
  intro x
  apply hp
  have hx := LinearMap.congr_fun hcomp x
  have hz := LinearMap.congr_fun hzero (a x)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx hz
  rw [hx, hz, LinearMap.zero_apply, map_zero]
