import Mathlib

/- The nilpotent columns force the simple-root pairings to vanish.
   The integral inverse Cartan matrix works in characteristic two as well.
   Supports then annihilate the product, and the rational trace recovers
   the top coefficient before scalar extension. -/

theorem Conjectures.LanglandsBridges.TransportedRootEulerVanishing : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2]
      (X : Type) (h : X → Fin 8 → k) (z : X → Fin 240 → k)
      (B : X → Matrix (Fin 248) (Fin 248) k)
      (simple : Fin 8 ↪ Fin 248),
      let row := fun a : Fin 8 → k =>
        ![2*a 0-a 1-a 2-a 4, 2*a 1-a 0, 2*a 2-a 0-a 3, 2*a 3-a 2,
          2*a 4-a 0-a 5, 2*a 5-a 4-a 6, 2*a 6-a 5-a 7, 2*a 7-a 6]
      (∀ x, h x ≠ 0 ∨ z x ≠ 0) →
      (∀ x, ∃ m : ℕ, B x ^ m = 0) →
      (∀ x, (z x = 0 → ∀ i j, B x j (simple i) =
        if j = simple i then row (h x) i else 0)) →
      (∀ x, ∃ i : Fin 240, z x i ≠ 0) ∧
      ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
        (pull : R →ₐ[ℚ] S) (trace : S →ₗ[ℚ] R) (u : S)
        (supp : Set X → AddSubgroup S)
        (c : Fin 240 → S) (total : Polynomial R),
        (∀ r, trace (u * pull r) = (696729600 : ℚ) • r) →
        supp ∅ = ⊥ → 1 ∈ supp Set.univ →
        (∀ A D : Set X, ∀ a ∈ supp A, ∀ b ∈ supp D, a*b ∈ supp (A ∩ D)) →
        (∀ i, c i ∈ supp {x | z x i = 0}) →
        total.map pull.toRingHom =
          (∏ i, (1 + Polynomial.C (c i) * Polynomial.X)) →
        (∏ i, c i) = 0 ∧ total.coeff 240 = 0) := by
  classical
  intro k _ _ X h z B simple row hx hn hcol
  have hnon (x : X) : ∃ i, z x i ≠ 0 := by
    by_contra! hh
    have hz : z x = 0 := funext hh
    have hhx := (hx x).resolve_right (not_not.mpr hz)
    obtain ⟨m,hm⟩ := hn x
    have hrow (i : Fin 8) : row (h x) i = 0 := by
      have hp (n : ℕ) : (B x ^ n) (simple i) (simple i) = (row (h x) i)^n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ,pow_succ,Matrix.mul_apply]
          simp [hcol x hz,mul_ite,ih]
      have hpow := (hp m).symm
      rw [hm,Matrix.zero_apply] at hpow
      exact eq_zero_of_pow_eq_zero hpow
    apply hhx
    have E0 := hrow 0
    have E1 := hrow 1
    have E2 := hrow 2
    have E3 := hrow 3
    have E4 := hrow 4
    have E5 := hrow 5
    have E6 := hrow 6
    have E7 := hrow 7
    norm_num [row] at E0 E1 E2 E3 E4 E5 E6 E7
    funext i
    fin_cases i <;> simp only [Pi.zero_apply]
    · change h x 0 = 0
      linear_combination 30 * E0 + 15 * E1 + 20 * E2 + 10 * E3 + 24 * E4 + 18 * E5 + 12 * E6 + 6 * E7
    · change h x 1 = 0
      linear_combination 15 * E0 + 8 * E1 + 10 * E2 + 5 * E3 + 12 * E4 + 9 * E5 + 6 * E6 + 3 * E7
    · change h x 2 = 0
      linear_combination 20 * E0 + 10 * E1 + 14 * E2 + 7 * E3 + 16 * E4 + 12 * E5 + 8 * E6 + 4 * E7
    · change h x 3 = 0
      linear_combination 10 * E0 + 5 * E1 + 7 * E2 + 4 * E3 + 8 * E4 + 6 * E5 + 4 * E6 + 2 * E7
    · change h x 4 = 0
      linear_combination 24 * E0 + 12 * E1 + 16 * E2 + 8 * E3 + 20 * E4 + 15 * E5 + 10 * E6 + 5 * E7
    · change h x 5 = 0
      linear_combination 18 * E0 + 9 * E1 + 12 * E2 + 6 * E3 + 15 * E4 + 12 * E5 + 8 * E6 + 4 * E7
    · change h x 6 = 0
      linear_combination 12 * E0 + 6 * E1 + 8 * E2 + 4 * E3 + 10 * E4 + 8 * E5 + 6 * E6 + 3 * E7
    · change h x 7 = 0
      linear_combination 6 * E0 + 3 * E1 + 4 * E2 + 2 * E3 + 5 * E4 + 4 * E5 + 3 * E6 + 2 * E7
  refine ⟨hnon,?_⟩
  intro R S _ _ _ _ pull trace u supp c total ht hs ho hm hc he
  have hp (s : Finset (Fin 240)) : (∏ i ∈ s, c i) ∈ supp {x | ∀ i ∈ s, z x i = 0} := by
    induction s using Finset.induction_on with
    | empty => simpa using ho
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha,show {x | ∀ i ∈ insert a s, z x i = 0} =
        {x | z x a = 0} ∩ {x | ∀ i ∈ s, z x i = 0} by ext; simp]
      exact hm _ _ _ (hc a) _ ih
  have hp0 := hp Finset.univ
  rw [show {x | ∀ i ∈ Finset.univ, z x i = 0} = ∅ by
    ext x
    change (∀ i ∈ Finset.univ, z x i = 0) ↔ False
    simp only [Finset.mem_univ,forall_const,iff_false]
    obtain ⟨i,hi⟩ := hnon x
    exact fun h => hi (h i),hs,AddSubgroup.mem_bot] at hp0
  refine ⟨hp0,?_⟩
  let F := fun i => (1 + Polynomial.C (c i) * Polynomial.X : Polynomial S)
  have hd (s : Finset (Fin 240)) :
      (∏ i ∈ s, F i).natDegree ≤ s.card ∧
      (∏ i ∈ s, F i).coeff s.card = ∏ i ∈ s, c i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
      constructor
      · apply (Polynomial.natDegree_mul_le ..).trans
        rw [add_comm s.card]
        refine Nat.add_le_add ?_ ih.1
        apply (Polynomial.natDegree_add_le ..).trans
        exact max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le)
      · unfold F at *
        rw [add_mul,one_mul,mul_assoc,mul_comm Polynomial.X,Polynomial.coeff_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1),
          zero_add,Polynomial.coeff_C_mul,Polynomial.coeff_mul_X,ih.2]
  have hh := (hd Finset.univ).2
  rw [Finset.card_univ,Fintype.card_fin,hp0] at hh
  have hzero : pull (total.coeff 240) = 0 := by
    change pull.toRingHom (total.coeff 240) = 0
    rw [← Polynomial.coeff_map,he]
    exact hh
  have htr := (ht (total.coeff 240)).symm
  rw [hzero,mul_zero,map_zero] at htr
  exact (smul_eq_zero.mp htr).resolve_left (by norm_num)
