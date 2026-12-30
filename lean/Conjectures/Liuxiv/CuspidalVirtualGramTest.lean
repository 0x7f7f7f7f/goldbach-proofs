import Mathlib

theorem Conjectures.Liuxiv.CuspidalVirtualGramTest : (∀ (G I J : Type) [Group G] [Fintype G] [Fintype I]
    (d : I → ℕ) (ρ : ∀ i, Representation ℂ G (Fin (d i) → ℂ))
    (m : I → ℤ) (U : J → Subgroup G) [∀ j, Fintype (U j)],
    (∀ i, 0 < d i) → (∀ i, Representation.IsIrreducible (ρ i)) →
    Function.Injective (fun i => (ρ i).character) →
  let χ := fun g : G => ∑ i, (m i : ℂ) * (ρ i).character g
  let W := fun i j => ⨅ u : U j, LinearMap.ker (ρ i u.val - 1)
  let C := fun j => ∑ g : G, χ g⁻¹ * ∑ u : U j, χ (g * u.val)
  (∀ j, C j = (Fintype.card G : ℂ) * Fintype.card (U j) *
    ∑ i, (m i : ℂ) ^ 2 * (Module.finrank ℂ (W i j) : ℂ) / d i) ∧
  ((∀ j, C j = 0) ↔ ∀ i, m i ≠ 0 → ∀ j, W i j = ⊥) ∧
  (χ ≠ 0 → (∀ j, C j = 0) → ∃ i, m i ≠ 0 ∧ ∀ j, W i j = ⊥)) := by
  classical
  intro G I J _ _ _ d ρ m U _ hd hir hn χ W C
  have cardNZ (H : Type) [Group H] [Fintype H] : (Nat.card H : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (cardNZ G)
  have ortho (i l) : (∑ g : G, (ρ l).character g⁻¹ * (ρ i).character g) =
      if l = i then (Fintype.card G : ℂ) else 0 := by
    letI := hir i
    letI := hir l
    have eqv : Nonempty (Representation.Equiv (ρ l) (ρ i)) ↔ l = i := by
      constructor
      · rintro ⟨e⟩
        exact hn (Representation.char_iso e)
      · rintro rfl
        exact ⟨Representation.Equiv.refl _⟩
    have he := Representation.char_orthonormal (ρ i) (ρ l)
    rw [eqv] at he
    rw [Finset.sum_congr rfl (fun g _ => mul_comm ((ρ l).character g⁻¹) ((ρ i).character g))]
    rw [inv_mul_eq_iff_eq_mul₀ (cardNZ G)] at he
    rw [he, Nat.card_eq_fintype_card]
    split_ifs <;> simp
  have orthχ (i) : (∑ g : G, χ g⁻¹ * (ρ i).character g) =
      (Fintype.card G : ℂ) * m i := by
    dsimp only [χ]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ortho i]
    simp [mul_comm]
  have shifted (i) (v : G) : (∑ g : G, χ g⁻¹ * (ρ i).character (g*v)) =
      ((Fintype.card G : ℂ) * m i / d i) * (ρ i).character v := by
    letI := hir i
    let T : Module.End ℂ (Fin (d i) → ℂ) := ∑ g : G, χ g⁻¹ • ρ i g
    have hcomm (u : G) : T * ρ i u = ρ i u * T := by
      dsimp only [T]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Fintype.sum_equiv (MulAut.conj u⁻¹).toEquiv
      intro g
      change (χ g⁻¹ • ρ i g) * ρ i u =
        ρ i u * (χ (u⁻¹*g*(u⁻¹)⁻¹)⁻¹ • ρ i (u⁻¹*g*(u⁻¹)⁻¹))
      have hχ : χ (u⁻¹*g*(u⁻¹)⁻¹)⁻¹ = χ g⁻¹ := by
        have he : (u⁻¹*g*(u⁻¹)⁻¹)⁻¹ = u⁻¹*g⁻¹*(u⁻¹)⁻¹ := by group
        rw [he]
        dsimp only [χ]
        simp_rw [Representation.char_conj]
      rw [hχ, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul]
      rw [← mul_assoc u, ← mul_assoc u, mul_inv_cancel, one_mul, inv_inv]
    let e : Representation.IntertwiningMap (ρ i) (ρ i) := ⟨T, hcomm⟩
    have hsurj : Function.Surjective (algebraMap ℂ (Representation.IntertwiningMap (ρ i) (ρ i))) :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := ρ i)).2
    obtain ⟨z,hz⟩ := hsurj e
    have he : T = z • (1 : Module.End ℂ (Fin (d i) → ℂ)) := by
      apply LinearMap.ext
      intro x
      exact DFunLike.congr_fun hz.symm x
    have htrace (u : G) : (∑ g : G, χ g⁻¹ * (ρ i).character (g*u)) =
        z * (ρ i).character u := by
      calc
        _ = LinearMap.trace ℂ _ (T * ρ i u) := by
          dsimp only [T]
          rw [Finset.sum_mul, map_sum]
          apply Finset.sum_congr rfl
          intro g _
          rw [smul_mul_assoc, ← map_mul, map_smul, smul_eq_mul]
          rfl
        _ = _ := by
          rw [he, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
          rfl
    have h1 := htrace 1
    simp only [mul_one, Representation.char_one, Module.finrank_pi, Fintype.card_fin] at h1
    rw [orthχ] at h1
    have hz' : (Fintype.card G : ℂ) * m i / d i = z :=
      (div_eq_iff (by exact_mod_cast (hd i).ne')).mpr h1
    rw [hz']
    exact htrace v
  have subgroup (i j) : (∑ u : U j, (ρ i).character u.val) =
      (Fintype.card (U j) : ℂ) * Module.finrank ℂ (W i j) := by
    let σ : Representation ℂ (U j) (Fin (d i) → ℂ) := (ρ i).comp (U j).subtype
    letI : Invertible (Nat.card (U j) : ℂ) := invertibleOfNonzero (cardNZ (U j))
    have he : σ.invariants = W i j := by
      ext x
      rw [Representation.mem_invariants]
      dsimp only [W]
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
        Module.End.one_apply, sub_eq_zero]
      rfl
    have hu := Representation.card_inv_mul_sum_char_eq_finrank σ
    rw [he, inv_mul_eq_iff_eq_mul₀ (cardNZ (U j)), Nat.card_eq_fintype_card] at hu
    exact hu
  have conv (v : G) : (∑ g : G, χ g⁻¹ * χ (g*v)) =
      ∑ i, ((m i : ℂ) * ((Fintype.card G : ℂ)*m i/d i)) * (ρ i).character v := by
    have expand (g : G) : χ g⁻¹ * χ (g*v) =
        ∑ i, (m i : ℂ) * (χ g⁻¹ * (ρ i).character (g*v)) := by
      change χ g⁻¹ * (∑ i, (m i : ℂ) * (ρ i).character (g*v)) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, shifted, mul_assoc]
  have gram (j) : C j = (Fintype.card G : ℂ) * Fintype.card (U j) *
      ∑ i, (m i : ℂ)^2 * (Module.finrank ℂ (W i j) : ℂ) / d i := by
    dsimp only [C]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [conv]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, subgroup]
    ring
  have van : (∀ j, C j = 0) ↔ ∀ i, m i ≠ 0 → ∀ j, W i j = ⊥ := by
    constructor
    · intro h i hm j
      have e := h j
      rw [gram] at e
      have nz (H : Type) [Group H] [Fintype H] : (Fintype.card H : ℂ) ≠ 0 := by
        rw [← Nat.card_eq_fintype_card]; exact cardNZ H
      have e' := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (nz G) (nz (U j)))
      have er : (∑ l, (m l : ℝ)^2 * (Module.finrank ℂ (W l j) : ℝ) / d l) = 0 := by
        exact_mod_cast e'
      have hi : (m i : ℝ)^2 * (Module.finrank ℂ (W i j) : ℝ) / d i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by positivity)).mp er i (Finset.mem_univ i)
      have hdi : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd i).ne'
      have hmi : (m i : ℝ) ≠ 0 := by exact_mod_cast hm
      have hdim : (Module.finrank ℂ (W i j) : ℝ) = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right hdi)).resolve_left (pow_ne_zero _ hmi)
      apply Submodule.finrank_eq_zero.mp
      exact_mod_cast hdim
    · intro h j
      rw [gram]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      by_cases hm : m i = 0
      · simp [hm]
      · simp [h i hm j]
  refine ⟨gram, van, ?_⟩
  intro hχ h
  by_contra! hh
  apply hχ
  funext g
  apply Finset.sum_eq_zero
  intro i _
  have hm : m i = 0 := by
    by_contra hne
    obtain ⟨j,hj⟩ := hh i hne
    exact hj (van.mp h i hne j)
  simp [hm]
