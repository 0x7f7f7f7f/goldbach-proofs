import Mathlib

theorem Conjectures.Liuxiv.TameOrbitProjector : (∀ (G V : Type) [Group G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Representation ℂ G V) (N I K : Subgroup G) [Fintype K]
    (χ : N →* ℂˣ) (η : I →* ℂˣ) (s u : V),
  (∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) →
  (∀ g : G, ∀ n ∈ N, g⁻¹ * n * g ∈ N) →
  (∀ g : G, g ∈ I ↔ ∀ n m : N, g⁻¹ * n.val * g = m.val → χ n = χ m) →
  (∃ n, χ n ≠ 1) → u ≠ 0 →
  (∀ n : N, π n.val u = (χ n).val • u) →
  (∀ i : I, π i.val u = (η i).val • u) →
  (∀ n : N, π n.val s = s) → (∀ k : K, π k.val s = s) →
  let A := ∑ k : K, π k.val (s + u)
  let good := ∀ i : I, i.val ∈ K → η i = 1
  letI : Decidable good := Classical.propDecidable good
  ‖A‖^2 = (Nat.card K : ℝ)^2 * ‖s‖^2 +
    (if good then (Nat.card K : ℝ) * Nat.card (K ⊓ I : Subgroup G) * ‖u‖^2 else 0) ∧
  (A ≠ 0 ↔ s ≠ 0 ∨ good)) := by
  intro G V _ _ _ _ π N I K _ χ η s u hunit _ hI hχne hu hπN hπI hπNs hπKs A good
  classical
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hu_c_ne : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
  have hχ_unit : ∀ n : N, starRingEnd ℂ (χ n).val * (χ n).val = 1 := by
    intro n
    have h := hunit n.val u u
    rw [hπN n, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    have h' : (starRingEnd ℂ (χ n).val * (χ n).val) * ((‖u‖ ^ 2 : ℝ) : ℂ) = 1 * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      simpa [mul_assoc, Complex.ofReal_pow] using h
    exact mul_right_cancel₀ hu_c_ne h'
  have hsu : inner ℂ s u = 0 := by
    rcases hχne with ⟨n₀, hn₀⟩
    have h1 : inner ℂ s u = (χ n₀).val * inner ℂ s u := by
      have h := (hunit n₀.val s u).symm
      rwa [hπNs n₀, hπN n₀, inner_smul_right] at h
    have h2 : (1 - (χ n₀).val) * inner ℂ s u = 0 := by linear_combination h1
    have hne : 1 - (χ n₀).val ≠ 0 := sub_ne_zero.mpr (fun h => hn₀ (Units.ext h.symm))
    exact (mul_eq_zero.mp h2).resolve_left hne
  have hπ_mul : ∀ (g h : G) (x : V), π (g * h) x = π g (π h x) := fun g h x => by
    rw [map_mul]; rfl
  have hπ_inv : ∀ (g : G) (x : V), π g⁻¹ (π g x) = x := fun g x => by
    rw [← hπ_mul, inv_mul_cancel, map_one]; rfl
  have hsk : ∀ k : K, inner ℂ s (π k.val u) = 0 := by
    intro k
    have h := (hunit k.val⁻¹ s (π k.val u)).symm
    have hks : π k.val⁻¹ s = s := hπKs k⁻¹
    rw [hks, hπ_inv] at h
    exact h.trans hsu
  let U : V := ∑ k : K, π k.val u
  have hA_eq : A = (Nat.card K : ℂ) • s + U := by
    dsimp [A, U]
    simp_rw [map_add, Finset.sum_add_distrib, hπKs, Finset.sum_const, Finset.card_univ]
    rw [Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ]
  have hsU : inner ℂ ((Nat.card K : ℂ) • s) U = 0 := by
    rw [inner_smul_left, inner_sum]
    simp [hsk]
  have hUs : inner ℂ U ((Nat.card K : ℂ) • s) = 0 := by
    rw [← inner_eq_zero_symm]
    exact hsU
  have hU_term : ∀ k : K, inner ℂ u (π k.val u) =
      if hk : k.val ∈ I then (η ⟨k.val, hk⟩).val * ((‖u‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro k
    split_ifs with hk
    · rw [hπI ⟨k.val, hk⟩, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    · have hk' : ¬ ∀ n m : N, k.val⁻¹ * n.val * k.val = m.val → χ n = χ m := by
        rwa [hI k.val] at hk
      push Not at hk'
      rcases hk' with ⟨n, m, hnm, hχne_nm⟩
      have hcomm : n.val * k.val = k.val * m.val := by
        calc n.val * k.val = k.val * (k.val⁻¹ * n.val * k.val) := by group
          _ = k.val * m.val := by rw [hnm]
      have h := (hunit n.val u (π k.val u)).symm
      rw [← hπ_mul, hcomm, hπ_mul, hπN n, hπN m, map_smul, inner_smul_left, inner_smul_right] at h
      have hmul : (1 - starRingEnd ℂ (χ n).val * (χ m).val) * inner ℂ u (π k.val u) = 0 := by
        linear_combination h
      have hfac : 1 - starRingEnd ℂ (χ n).val * (χ m).val ≠ 0 := by
        intro heq
        have h1 : starRingEnd ℂ (χ n).val * (χ m).val = 1 := (sub_eq_zero.mp heq).symm
        have h2 : (χ n).val * (starRingEnd ℂ (χ n).val * (χ m).val) = (χ n).val := by rw [h1, mul_one]
        have h3 : (χ n).val * starRingEnd ℂ (χ n).val = 1 := by rw [mul_comm, hχ_unit n]
        rw [← mul_assoc, h3, one_mul] at h2
        exact hχne_nm (Units.ext h2.symm)
      exact (mul_eq_zero.mp hmul).resolve_left hfac
  have hchar_sum : (∑ j : (K ⊓ I : Subgroup G), (η ⟨j.val, j.2.2⟩).val) =
      if good then (Nat.card (K ⊓ I : Subgroup G) : ℂ) else 0 := by
    split_ifs with hgood
    · have : ∀ j : (K ⊓ I : Subgroup G), (η ⟨j.val, j.2.2⟩).val = 1 := fun j => by
        rw [hgood ⟨j.val, j.2.2⟩ j.2.1]; rfl
      simp [this, Nat.card_eq_fintype_card]
    · simp only [good, not_forall] at hgood
      rcases hgood with ⟨i₀, hi₀K, hi₀ne⟩
      let j₀ : (K ⊓ I : Subgroup G) := ⟨i₀.val, ⟨hi₀K, i₀.2⟩⟩
      let S := ∑ j : (K ⊓ I : Subgroup G), (η ⟨j.val, j.2.2⟩).val
      have hshift : (η i₀).val * S = S := by
        dsimp [S]
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft j₀) _ _ (fun j => ?_)
        change (η i₀).val * (η ⟨j.val, j.2.2⟩).val = (η ⟨i₀.val * j.val, _⟩).val
        have : (⟨i₀.val * j.val, (j₀ * j).2.2⟩ : I) = i₀ * ⟨j.val, j.2.2⟩ := rfl
        rw [this, map_mul, Units.val_mul]
      have hmul : (1 - (η i₀).val) * S = 0 := by linear_combination -hshift
      have hne : 1 - (η i₀).val ≠ 0 := sub_ne_zero.mpr (fun h => hi₀ne (Units.ext h.symm))
      exact (mul_eq_zero.mp hmul).resolve_left hne
  have hU_norm : ((‖U‖ ^ 2 : ℝ) : ℂ) =
      (Nat.card K : ℂ) * ((if good then (Nat.card (K ⊓ I : Subgroup G) : ℂ) else 0) * ((‖u‖ ^ 2 : ℝ) : ℂ)) := by
    have h0 : ((‖U‖ ^ 2 : ℝ) : ℂ) = inner ℂ U U := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    rw [h0]
    dsimp [U]
    rw [sum_inner]
    simp_rw [inner_sum]
    have hreidx : ∀ k₁ : K, (∑ k₂ : K, inner ℂ (π k₁.val u) (π k₂.val u)) =
        ∑ k : K, inner ℂ u (π k.val u) := by
      intro k₁
      refine (Fintype.sum_equiv (Equiv.mulLeft k₁) _ _ (fun k => ?_)).symm
      change inner ℂ u (π k.val u) = inner ℂ (π k₁.val u) (π (k₁.val * k.val) u)
      rw [hπ_mul, hunit k₁.val]
    simp_rw [hreidx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    congr 1
    simp_rw [hU_term]
    have hfact : (∑ k : K, if hk : k.val ∈ I then (η ⟨k.val, hk⟩).val * ((‖u‖ ^ 2 : ℝ) : ℂ) else 0) =
        (∑ k : K, if hk : k.val ∈ I then (η ⟨k.val, hk⟩).val else 0) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs <;> simp
    rw [hfact, ← hchar_sum]
    congr 1
    rw [Finset.sum_dite]
    simp only [Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun (k : {k : K // k ∈ Finset.univ.filter (fun k : K => k.val ∈ I)}) _ =>
      (⟨k.1.val, ⟨k.1.2, (Finset.mem_filter.mp k.2).2⟩⟩ : (K ⊓ I : Subgroup G)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : (K ⊓ I : Subgroup G) => x.val) h)))
      (fun j _ => ⟨⟨⟨j.val, j.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2.2⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hnorm_eq : ‖A‖ ^ 2 = (Nat.card K : ℝ) ^ 2 * ‖s‖ ^ 2 +
      (if good then (Nat.card K : ℝ) * Nat.card (K ⊓ I : Subgroup G) * ‖u‖ ^ 2 else 0) := by
    apply Complex.ofReal_injective
    have h0 : ((‖A‖ ^ 2 : ℝ) : ℂ) = inner ℂ A A := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    rw [h0, hA_eq, inner_add_left, inner_add_right, inner_add_right, hsU, hUs, add_zero, zero_add]
    have hss : inner ℂ ((Nat.card K : ℂ) • s) ((Nat.card K : ℂ) • s) =
        (((Nat.card K : ℝ) ^ 2 * ‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [sq, mul_assoc]
    have hUU : inner ℂ U U = ((‖U‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    rw [hss, hUU, hU_norm]
    split_ifs <;> push_cast <;> ring
  refine ⟨by convert hnorm_eq, ?_⟩
  have hA_iff : A ≠ 0 ↔ 0 < ‖A‖ ^ 2 := by
    constructor
    · intro h; exact sq_pos_of_pos (norm_pos_iff.mpr h)
    · intro h hA0; rw [hA0] at h; simp at h
  rw [hA_iff, hnorm_eq]
  have hK_pos : 0 < (Nat.card K : ℝ) := by exact_mod_cast (Nat.card_pos (α := K))
  have hKI_pos : 0 < (Nat.card (K ⊓ I : Subgroup G) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := (K ⊓ I : Subgroup G)))
  constructor
  · intro h
    by_contra hneg
    push Not at hneg
    rcases hneg with ⟨hs0, hgood⟩
    simp [hs0, hgood] at h
  · intro h
    rcases h with hsne | hgood
    · have hs_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsne)
      split_ifs <;> positivity
    · rw [ite_eq_left hgood]
      positivity
