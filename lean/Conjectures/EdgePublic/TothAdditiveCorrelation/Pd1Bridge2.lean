import Conjectures.EdgePublic.TothAdditiveCorrelation.Pd1Bridge1

namespace TothAddCorrProof
noncomputable section
open scoped Classical

lemma pb_sn_marked_orbit_card {n r : ℕ} (L : Fin r → ℕ)
    (hL : ∀ u, 1 ≤ L u) (hsum : ∑ u : Fin r, L u ≤ n) :
    Fintype.card {p : Equiv.Perm (Fin n) × (Fin r → Fin n) //
      (∀ u v, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)) ∧
      (∀ u, Function.minimalPeriod p.1 (p.2 u) = L u)} = n.factorial := by
  let I := Σ u : Fin r, Fin (L u)
  have hI_card : Fintype.card I = ∑ u : Fin r, L u := by
    simp [I, Fintype.card_sigma, Fintype.card_fin]
  let T := Σ (v : I ↪ Fin n), Equiv.Perm {y : Fin n // y ∉ Set.range v}
  have hT_card : Fintype.card T = n.factorial := by
    rw [Fintype.card_sigma]
    have hperm_card : ∀ v : I ↪ Fin n,
        Fintype.card (Equiv.Perm {y : Fin n // y ∉ Set.range v}) = (n - ∑ u : Fin r, L u).factorial := by
      intro v
      rw [Fintype.card_perm]
      congr 1
      have hsub : Fintype.card {y : Fin n // y ∉ Set.range v} =
          (Finset.univ \ Finset.univ.image v).card := by
        rw [Fintype.card_subtype]
        congr 1; ext y; simp
      rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ v.injective, Finset.card_univ, hI_card]
    simp_rw [hperm_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hI_card, mul_comm]
    exact Nat.factorial_mul_descFactorial hsum
  rw [← hT_card]
  refine Fintype.card_congr ?_
  -- Helper: build permutation from (v : I ↪ Fin n, ρ : Perm (compl v))
  let mkFun : T → Fin n → Fin n := fun t y =>
    if hy : y ∈ Set.range t.1 then
      let idx := Classical.choose hy
      t.1 ⟨idx.1, ⟨(idx.2.val + 1) % L idx.1, Nat.mod_lt _ (hL idx.1)⟩⟩
    else
      (t.2 ⟨y, hy⟩).1
  let mkInv : T → Fin n → Fin n := fun t y =>
    if hy : y ∈ Set.range t.1 then
      let idx := Classical.choose hy
      t.1 ⟨idx.1, ⟨(idx.2.val + L idx.1 - 1) % L idx.1, Nat.mod_lt _ (hL idx.1)⟩⟩
    else
      (t.2.symm ⟨y, hy⟩).1
  have hmkFun_v : ∀ (t : T) (u : Fin r) (k : Fin (L u)),
      mkFun t (t.1 ⟨u, k⟩) = t.1 ⟨u, ⟨(k.val + 1) % L u, Nat.mod_lt _ (hL u)⟩⟩ := by
    rintro ⟨v, ρ⟩ u k
    have hm : v ⟨u, k⟩ ∈ Set.range v := ⟨⟨u, k⟩, rfl⟩
    simp only [mkFun, dif_pos hm]
    have hch : Classical.choose hm = ⟨u, k⟩ := v.injective (Classical.choose_spec hm)
    rw [hch]
  have hmkInv_v : ∀ (t : T) (u : Fin r) (k : Fin (L u)),
      mkInv t (t.1 ⟨u, k⟩) = t.1 ⟨u, ⟨(k.val + L u - 1) % L u, Nat.mod_lt _ (hL u)⟩⟩ := by
    rintro ⟨v, ρ⟩ u k
    have hm : v ⟨u, k⟩ ∈ Set.range v := ⟨⟨u, k⟩, rfl⟩
    simp only [mkInv, dif_pos hm]
    have hch : Classical.choose hm = ⟨u, k⟩ := v.injective (Classical.choose_spec hm)
    rw [hch]
  let mkPerm : T → Equiv.Perm (Fin n) := fun t =>
    ⟨mkFun t, mkInv t,
      fun y => by
        rcases t with ⟨v, ρ⟩
        by_cases hy : y ∈ Set.range v
        · rcases hy with ⟨⟨u, k⟩, rfl⟩
          rw [hmkFun_v ⟨v, ρ⟩ u k, hmkInv_v ⟨v, ρ⟩ u _]
          congr 1; congr 1; apply Fin.ext
          dsimp only
          have hLu : 0 < L u := hL u
          have hk : k.val < L u := k.isLt
          by_cases hlast : k.val + 1 = L u
          · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hlt : k.val + 1 < L u := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have h1 : k.val + 1 + L u - 1 = k.val + L u := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · simp only [mkFun, dif_neg hy]
          have hy2 : (ρ ⟨y, hy⟩).1 ∉ Set.range v := (ρ ⟨y, hy⟩).2
          simp only [mkInv, dif_neg hy2, Subtype.coe_eta, Equiv.symm_apply_apply],
      fun y => by
        rcases t with ⟨v, ρ⟩
        by_cases hy : y ∈ Set.range v
        · rcases hy with ⟨⟨u, k⟩, rfl⟩
          rw [hmkInv_v ⟨v, ρ⟩ u k, hmkFun_v ⟨v, ρ⟩ u _]
          congr 1; congr 1; apply Fin.ext
          dsimp only
          have hLu : 0 < L u := hL u
          have hk : k.val < L u := k.isLt
          rw [Nat.mod_add_mod]
          have h1 : k.val + L u - 1 + 1 = k.val + L u := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · simp only [mkInv, dif_neg hy]
          have hy2 : (ρ.symm ⟨y, hy⟩).1 ∉ Set.range v := (ρ.symm ⟨y, hy⟩).2
          simp only [mkFun, dif_neg hy2, Subtype.coe_eta, Equiv.apply_symm_apply]⟩
  have hmkPerm_iter : ∀ (t : T) (u : Fin r) (k : ℕ),
      (mkPerm t ^ k) (t.1 ⟨u, ⟨0, hL u⟩⟩) = t.1 ⟨u, ⟨k % L u, Nat.mod_lt _ (hL u)⟩⟩ := by
    intro t u k
    induction k with
    | zero => simp [Nat.zero_mod]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change mkFun t (t.1 ⟨u, ⟨k % L u, Nat.mod_lt _ (hL u)⟩⟩) = _
      rw [hmkFun_v t u _]
      congr 1; congr 1; apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod]
  let toT : {p : Equiv.Perm (Fin n) × (Fin r → Fin n) //
      (∀ u v, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)) ∧
      (∀ u, Function.minimalPeriod p.1 (p.2 u) = L u)} → T :=
    fun ⟨⟨σ, x⟩, hdisj, hper⟩ =>
      let vfun : I → Fin n := fun idx => (σ ^ idx.2.val) (x idx.1)
      have hv_inj : Function.Injective vfun := by
        rintro ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ h
        by_cases hu : u₁ = u₂
        · subst hu
          have hk : k₁.val = k₂.val := by
            have h1 : (⟨k₁.val, by rw [hper u₁]; exact k₁.isLt⟩ : Fin (Function.minimalPeriod σ (x u₁))) =
                ⟨k₂.val, by rw [hper u₁]; exact k₂.isLt⟩ :=
              pb_pow_inj_on_fin_minimalPeriod σ (x u₁) h
            exact Fin.mk.inj h1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
        · exfalso
          have hc1 : σ.SameCycle (x u₁) (vfun ⟨u₁, k₁⟩) := ⟨(k₁.val : ℤ), by rw [zpow_natCast]⟩
          have hc2 : σ.SameCycle (x u₂) (vfun ⟨u₂, k₂⟩) := ⟨(k₂.val : ℤ), by rw [zpow_natCast]⟩
          exact hdisj u₁ u₂ hu (hc1.trans (h ▸ hc2.symm))
      let v : I ↪ Fin n := ⟨vfun, hv_inj⟩
      have hinv : ∀ y : Fin n, y ∉ Set.range v ↔ σ y ∉ Set.range v := by
        intro y
        have hmem : ∀ z : Fin n, z ∈ Set.range v ↔ ∃ u : Fin r, σ.SameCycle (x u) z := by
          intro z
          constructor
          · rintro ⟨⟨u, k⟩, rfl⟩
            exact ⟨u, (k.val : ℤ), by rw [zpow_natCast]; rfl⟩
          · rintro ⟨u, hc⟩
            rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hc
            obtain ⟨k, hk⟩ := hc
            exact ⟨⟨u, ⟨k.val, by rw [← hper u]; exact k.isLt⟩⟩, hk⟩
        rw [hmem y, hmem (σ y)]
        exact not_congr (exists_congr fun u => Equiv.Perm.sameCycle_apply_right.symm)
      let ρ : Equiv.Perm {y : Fin n // y ∉ Set.range v} := σ.subtypePerm fun y => (hinv y).symm
      ⟨v, ρ⟩
  refine
    { toFun := toT
      invFun := fun t =>
        let σ := mkPerm t
        let x : Fin r → Fin n := fun u => t.1 ⟨u, ⟨0, hL u⟩⟩
        have hper : ∀ u : Fin r, Function.minimalPeriod σ (x u) = L u := by
          intro u
          exact pb_minimalPeriod_of_cycle (hL u) σ (fun k : Fin (L u) => t.1 ⟨u, k⟩)
            (fun k₁ k₂ h => by
              have := t.1.injective h
              exact eq_of_heq (Sigma.mk.inj this).2)
            (fun k => hmkFun_v t u k) ⟨0, hL u⟩
        have hdisj : ∀ u₁ u₂, u₁ ≠ u₂ → ¬ σ.SameCycle (x u₁) (x u₂) := by
          intro u₁ u₂ hne hc
          rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hc
          obtain ⟨k, hk⟩ := hc
          rw [hmkPerm_iter t u₁ k.val] at hk
          have := t.1.injective hk
          exact hne (Sigma.mk.inj this).1
        ⟨(σ, x), hdisj, hper⟩
      left_inv := fun p => by
        rcases p with ⟨⟨σ, x⟩, hdisj, hper⟩
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · apply Equiv.ext; intro y
          let t := toT ⟨(σ, x), hdisj, hper⟩
          have ht1 : ∀ (u : Fin r) (k : Fin (L u)), t.1 ⟨u, k⟩ = (σ ^ k.val) (x u) := fun _ _ => rfl
          by_cases hy : ∃ u : Fin r, σ.SameCycle (x u) y
          · obtain ⟨u, hc⟩ := hy
            rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hc
            obtain ⟨k, hk⟩ := hc
            let k' : Fin (L u) := ⟨k.val, by rw [← hper u]; exact k.isLt⟩
            have hy_eq : y = t.1 ⟨u, k'⟩ := hk.symm
            change mkFun t y = σ y
            rw [hy_eq, hmkFun_v t u k', ht1, ht1]
            dsimp only
            have hmod : (k'.val + 1) % L u = (k.val + 1) % Function.minimalPeriod σ (x u) := by
              dsimp only [k']; congr 1; exact (hper u).symm
            rw [pb_pow_eq_iterate, hmod, Function.iterate_mod_minimalPeriod_eq,
              Function.iterate_succ_apply', ← pb_pow_eq_iterate]
          · have hnotmem : y ∉ Set.range t.1 := by
              rintro ⟨⟨u, k⟩, hk⟩
              exact hy ⟨u, (k.val : ℤ), by rw [zpow_natCast]; exact hk⟩
            change mkFun t y = σ y
            dsimp only [mkFun]
            rw [dif_neg hnotmem]
            rfl
        · funext u
          change (σ ^ 0) (x u) = x u
          simp
      right_inv := fun ⟨v, ρ⟩ => by
        let t : T := ⟨v, ρ⟩
        have hv_eq : (toT ⟨(mkPerm t, fun u => v ⟨u, ⟨0, hL u⟩⟩),
            fun u₁ u₂ hne hc => by
              rw [pb_sameCycle_iff_exists_lt_minimalPeriod] at hc
              obtain ⟨k, hk⟩ := hc
              rw [hmkPerm_iter t u₁ k.val] at hk
              exact hne (Sigma.mk.inj (v.injective hk)).1,
            fun u => pb_minimalPeriod_of_cycle (hL u) (mkPerm t) (fun k : Fin (L u) => v ⟨u, k⟩)
              (fun k₁ k₂ h => eq_of_heq (Sigma.mk.inj (v.injective h)).2)
              (fun k => hmkFun_v t u k) ⟨0, hL u⟩⟩).1 = v := by
          apply Function.Embedding.ext; rintro ⟨u, k⟩
          change (mkPerm t ^ k.val) (v ⟨u, ⟨0, hL u⟩⟩) = v ⟨u, k⟩
          rw [hmkPerm_iter t u k.val]
          congr 1; congr 1; apply Fin.ext
          exact Nat.mod_eq_of_lt k.isLt
        have hstep : ∀ (v' : I ↪ Fin n) (hv' : v' = v) (ρ' : Equiv.Perm {y : Fin n // y ∉ Set.range v'})
            (hval : ∀ z (hz : z ∉ Set.range v), (ρ' ⟨z, hv' ▸ hz⟩).1 = (ρ ⟨z, hz⟩).1),
            HEq ρ' ρ := by
          rintro _ rfl ρ' hval
          refine heq_of_eq ?_
          apply Equiv.ext; rintro ⟨z, hz⟩
          apply Subtype.ext
          exact hval z hz
        exact Sigma.ext hv_eq (hstep _ hv_eq _ fun z hz => by
          change mkFun t z = (ρ ⟨z, hz⟩).1
          dsimp only [mkFun, t]
          rw [dif_neg hz]) }

def pb_simplexFinset (n r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.Icc 1 n).filter fun L => ∑ u : Fin r, L u ≤ n

lemma pb_mem_simplexFinset {n r : ℕ} {L : Fin r → ℕ} :
    L ∈ pb_simplexFinset n r ↔ (∀ u : Fin r, 1 ≤ L u) ∧ ∑ u : Fin r, L u ≤ n := by
  simp only [pb_simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun u => (h1 u).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun u => ⟨h1 u, ?_⟩, h2⟩
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)) h2

lemma pb_simplex_sum_tendsto {r : ℕ} (a : Fin r → ℕ) (ha : ∀ u, 1 ≤ a u) :
    Filter.Tendsto
      (fun n : ℕ => (∑ L ∈ pb_simplexFinset n r, ∏ u : Fin r, (L u : ℝ) ^ (a u - 1)) /
        (n : ℝ) ^ (∑ u : Fin r, a u))
      Filter.atTop
      (nhds ((∏ u : Fin r, ((a u - 1).factorial : ℝ)) / ((∑ u : Fin r, a u).factorial : ℝ))) := by
  induction r with
  | zero =>
    have hcard : ∀ n : ℕ, (pb_simplexFinset n 0).card = 1 := by
      intro n
      have h1 : pb_simplexFinset n 0 = Finset.univ := by
        ext L; simp only [pb_mem_simplexFinset, Finset.mem_univ, iff_true]
        exact ⟨fun u => Fin.elim0 u, by simp⟩
      rw [h1, Finset.card_univ, Fintype.card_unique]
    have hfun : (fun n : ℕ => (∑ L ∈ pb_simplexFinset n 0, ∏ u : Fin 0, (L u : ℝ) ^ (a u - 1)) /
        (n : ℝ) ^ (∑ u : Fin 0, a u)) = fun _ => (1 : ℝ) := by
      funext n
      simp [hcard n]
    rw [hfun]
    simp
  | succ r ih =>
    let a' : Fin r → ℕ := fun u => a u.succ
    let B : ℕ := ∑ u : Fin r, a' u
    let C' : ℝ := (∏ u : Fin r, ((a' u - 1).factorial : ℝ)) / (B.factorial : ℝ)
    let S : ℕ → ℝ := fun m => ∑ L ∈ pb_simplexFinset m r, ∏ u : Fin r, (L u : ℝ) ^ (a' u - 1)
    have hih := ih a' (fun u => ha u.succ)
    let ε : ℕ → ℝ := fun m => if m = 0 then 0 else S m / (m : ℝ) ^ B - C'
    have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => S m / (m : ℝ) ^ B - C') Filter.atTop (nhds 0) := by
        have hsub := hih.sub (tendsto_const_nhds (x := C'))
        simpa [S, B, C', sub_self] using hsub
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      simp [ε, Nat.pos_iff_ne_zero.mp hm]
    have hS_decomp : ∀ m : ℕ, S m = (C' + ε m) * (m : ℝ) ^ B := by
      intro m
      by_cases hm : m = 0
      · subst hm
        simp only [ε, ↓reduceIte, add_zero]
        by_cases hr : r = 0
        · subst hr
          have hB0 : B = 0 := by simp [B]
          have hC1 : C' = 1 := by simp [C', B]
          have hS1 : S 0 = 1 := by
            have h1 : pb_simplexFinset 0 0 = Finset.univ := by
              ext L; simp only [pb_mem_simplexFinset, Finset.mem_univ, iff_true]
              exact ⟨fun u => Fin.elim0 u, by simp⟩
            have hcard : (pb_simplexFinset 0 0).card = 1 := by
              rw [h1, Finset.card_univ, Fintype.card_unique]
            simp [S, hcard]
          rw [hB0, hC1, hS1]; simp
        · have hBpos : 0 < B := by
            have h0 : (⟨0, Nat.pos_of_ne_zero hr⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
            have hle := Finset.single_le_sum (f := a') (fun _ _ => Nat.zero_le _) h0
            have := ha ((⟨0, Nat.pos_of_ne_zero hr⟩ : Fin r).succ)
            dsimp only [B, a'] at hle ⊢
            omega
          have hS0 : S 0 = 0 := by
            have hempty : pb_simplexFinset 0 r = ∅ := by
              ext L
              simp only [pb_mem_simplexFinset, Finset.notMem_empty, iff_false, not_and]
              intro h1 h2
              have h0 : (⟨0, Nat.pos_of_ne_zero hr⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
              have hle := Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) h0
              have := h1 ⟨0, Nat.pos_of_ne_zero hr⟩
              omega
            simp [S, hempty]
          rw [hS0, Nat.cast_zero, zero_pow hBpos.ne', mul_zero]
      · simp only [ε, hm, ↓reduceIte]
        have hmpos : (m : ℝ) ^ B ≠ 0 := by positivity
        field_simp [hmpos]
        ring
    -- Split pb_simplexFinset n (r + 1) by L 0 = k ∈ Icc 1 n
    have hsplit : ∀ n : ℕ,
        ∑ L ∈ pb_simplexFinset n (r + 1), ∏ u : Fin (r + 1), (L u : ℝ) ^ (a u - 1) =
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (a 0 - 1) * S (n - k) := by
      intro n
      let F : ℕ → Finset (Fin (r + 1) → ℕ) := fun k =>
        (pb_simplexFinset n (r + 1)).filter fun L => L 0 = k
      have hpart : pb_simplexFinset n (r + 1) = (Finset.Icc 1 n).biUnion F := by
        ext L
        simp only [F, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hL
          have hmem := pb_mem_simplexFinset.mp hL
          refine ⟨L 0, ⟨hmem.1 0, ?_⟩, hL, rfl⟩
          exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)) hmem.2
        · rintro ⟨_, _, hL, _⟩; exact hL
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) F := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun L : Fin (r + 1) → ℕ => fun u : Fin r => L u.succ) ?_ ?_ ?_ ?_
      · intro L hL
        have hL1 := pb_mem_simplexFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hL)).1
        have hL0 : L 0 = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hL)).2
        refine Finset.mem_coe.mpr (pb_mem_simplexFinset.mpr ⟨fun u => hL1.1 u.succ, ?_⟩)
        have hsum_succ := Fin.sum_univ_succ L
        omega
      · intro L₁ h₁ L₂ h₂ heq
        funext i
        refine Fin.cases ?_ ?_ i
        · exact (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.trans
            (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.symm
        · intro u; exact congrFun heq u
      · intro L' hL'
        have hL'1 := pb_mem_simplexFinset.mp (Finset.mem_coe.mp hL')
        refine ⟨Fin.cons k L', ?_, by funext u; simp⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, by simp⟩)
        rw [pb_mem_simplexFinset]
        refine ⟨fun i => Fin.cases hk_pos hL'1.1 i, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro L hL
        rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hL).2]
    -- Main term + error term
    have hsum_exp : ∑ u : Fin (r + 1), a u = a 0 + B := Fin.sum_univ_succ a
    let q : ℝ → ℝ := fun x => x ^ (a 0 - 1) * (1 - x) ^ B
    have hq_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |q x - q y| ≤ ((a 0 - 1 + B : ℕ) : ℝ) * |x - y| := by
      intro x hx y hy
      have hdecomp : q x - q y =
          (x ^ (a 0 - 1) - y ^ (a 0 - 1)) * (1 - x) ^ B +
          y ^ (a 0 - 1) * ((1 - x) ^ B - (1 - y) ^ B) := by simp only [q]; ring
      rw [hdecomp]
      calc |(x ^ (a 0 - 1) - y ^ (a 0 - 1)) * (1 - x) ^ B +
            y ^ (a 0 - 1) * ((1 - x) ^ B - (1 - y) ^ B)|
          ≤ |x ^ (a 0 - 1) - y ^ (a 0 - 1)| * |(1 - x) ^ B| +
            |y ^ (a 0 - 1)| * |(1 - x) ^ B - (1 - y) ^ B| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ((a 0 - 1 : ℕ) : ℝ) * |x - y| * 1 + 1 * ((B : ℝ) * |(1 - x) - (1 - y)|) := by
            have h1 := pb_pow_lipschitz (a 0 - 1) hx hy
            have h2 := pb_pow_lipschitz B (show 1 - x ∈ Set.Icc 0 1 by constructor <;> linarith [hx.1, hx.2])
              (show 1 - y ∈ Set.Icc 0 1 by constructor <;> linarith [hy.1, hy.2])
            have h3 : |(1 - x) ^ B| ≤ 1 := by
              rw [abs_of_nonneg (pow_nonneg (by linarith [hx.2]) _)]
              exact pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
            have h4 : |y ^ (a 0 - 1)| ≤ 1 := by
              rw [abs_of_nonneg (pow_nonneg hy.1 _)]
              exact pow_le_one₀ hy.1 hy.2
            gcongr
        _ = ((a 0 - 1 + B : ℕ) : ℝ) * |x - y| := by
            have : |(1 - x) - (1 - y)| = |x - y| := by
              rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
            rw [this]; push_cast; ring
    have hmain_tendsto : Filter.Tendsto
        (fun n : ℕ => C' * ((∑ k ∈ Finset.Icc 1 n, q ((k : ℝ) / (n : ℝ))) / (n : ℝ)))
        Filter.atTop
        (nhds ((∏ u : Fin (r + 1), ((a u - 1).factorial : ℝ)) / ((∑ u : Fin (r + 1), a u).factorial : ℝ))) := by
      have hriem : Filter.Tendsto
          (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, q ((k : ℝ) / (n : ℝ))) / (n : ℝ))
          Filter.atTop (nhds (∫ t in (0 : ℝ)..1, q t)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        let M : ℝ := ((a 0 - 1 + B : ℕ) : ℝ) + 2
        have hM : 0 < M := by positivity
        obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
        refine ⟨max N 1, fun n hn => ?_⟩
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiff_sum : ∑ k ∈ Finset.Icc 1 n, q ((k : ℝ) / (n : ℝ)) -
            ∑ k ∈ Finset.range n, q ((k : ℝ) / (n : ℝ)) = q 1 - q 0 := by
          have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
          have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hIcc, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp [hn_pos.ne']
        have herr1 := pb_riemann_sum_err (M := ((a 0 - 1 + B : ℕ) : ℝ)) (by positivity)
          (by fun_prop) hq_lip (by omega : 0 < n)
        have hq01 : |q 1 - q 0| ≤ 2 := by
          have hq1 : |q 1| ≤ 1 := by
            simp only [q]; rw [abs_mul, abs_of_nonneg (pow_nonneg zero_le_one _),
              abs_of_nonneg (pow_nonneg (by norm_num) _)]
            have : (1 - (1 : ℝ)) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            simpa using this
          have hq0 : |q 0| ≤ 1 := by
            simp only [q]; rw [abs_mul, abs_of_nonneg (pow_nonneg le_rfl _),
              abs_of_nonneg (pow_nonneg (by norm_num) _)]
            have : (0 : ℝ) ^ (a 0 - 1) ≤ 1 := pow_le_one₀ le_rfl zero_le_one
            simpa using this
          linarith [abs_sub (q 1) (q 0)]
        rw [Real.dist_eq]
        calc |(∑ k ∈ Finset.Icc 1 n, q ((k : ℝ) / (n : ℝ))) / (n : ℝ) - ∫ t in (0 : ℝ)..1, q t|
            = |((∑ k ∈ Finset.range n, q ((k : ℝ) / (n : ℝ))) / (n : ℝ) - ∫ t in (0 : ℝ)..1, q t) +
                (q 1 - q 0) / (n : ℝ)| := by
                congr 1
                have : (∑ k ∈ Finset.Icc 1 n, q ((k : ℝ) / (n : ℝ))) / (n : ℝ) -
                    (∑ k ∈ Finset.range n, q ((k : ℝ) / (n : ℝ))) / (n : ℝ) = (q 1 - q 0) / (n : ℝ) := by
                  rw [← sub_div, hdiff_sum]
                linarith
          _ ≤ |(∑ k ∈ Finset.range n, q ((k : ℝ) / (n : ℝ))) / (n : ℝ) - ∫ t in (0 : ℝ)..1, q t| +
              |(q 1 - q 0) / (n : ℝ)| := abs_add_le _ _
          _ ≤ ((a 0 - 1 + B : ℕ) : ℝ) / (n : ℝ) + 2 / (n : ℝ) := by
              gcongr
              rw [abs_div, abs_of_pos hn_pos]
              gcongr
          _ = M / (n : ℝ) := by simp only [M]; ring
          _ < δ := by
              rw [div_lt_iff₀ hn_pos]
              have h1 : M / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
              have h2 := (div_lt_iff₀ hδ).mp h1
              linarith
      have hprod_lim := hriem.const_mul C'
      convert hprod_lim using 2
      rw [pb_beta_integral (a 0 - 1) B]
      have ha0 : 1 ≤ a 0 := ha 0
      have hsum_eq : a 0 - 1 + B + 1 = ∑ u : Fin (r + 1), a u := by
        rw [hsum_exp]; omega
      rw [hsum_eq, Fin.prod_univ_succ]
      simp only [C', a']
      have hBf : (B.factorial : ℝ) ≠ 0 := by positivity
      have hSf : ((∑ u : Fin (r + 1), a u).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hBf, hSf]
    have herr_tendsto : Filter.Tendsto
        (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (a 0 - 1) * ε (n - k) * ((n - k : ℕ) : ℝ) ^ B) /
          (n : ℝ) ^ (a 0 + B))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (pb_cesaro_zero hε_tendsto)
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hn_pos _)]
      calc |∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (a 0 - 1) * ε (n - k) * ((n - k : ℕ) : ℝ) ^ B| / (n : ℝ) ^ (a 0 + B)
          ≤ (∑ k ∈ Finset.Icc 1 n, |(k : ℝ) ^ (a 0 - 1) * ε (n - k) * ((n - k : ℕ) : ℝ) ^ B|) / (n : ℝ) ^ (a 0 + B) := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (∑ k ∈ Finset.Icc 1 n, (n : ℝ) ^ (a 0 - 1) * |ε (n - k)| * (n : ℝ) ^ B) / (n : ℝ) ^ (a 0 + B) := by
            gcongr with k hk
            have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
            have habs : |(k : ℝ) ^ (a 0 - 1) * ε (n - k) * ((n - k : ℕ) : ℝ) ^ B| =
                (k : ℝ) ^ (a 0 - 1) * |ε (n - k)| * ((n - k : ℕ) : ℝ) ^ B := by
              rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (k : ℝ) ^ (a 0 - 1) by positivity),
                abs_of_nonneg (show 0 ≤ ((n - k : ℕ) : ℝ) ^ B by positivity)]
            rw [habs]
            have h1 : (k : ℝ) ^ (a 0 - 1) ≤ (n : ℝ) ^ (a 0 - 1) := by
              gcongr
            have h2 : ((n - k : ℕ) : ℝ) ^ B ≤ (n : ℝ) ^ B := by
              gcongr; exact Nat.sub_le n k
            have hnn1 : 0 ≤ (k : ℝ) ^ (a 0 - 1) := pow_nonneg (Nat.cast_nonneg k) _
            have hnn2 : 0 ≤ |ε (n - k)| := abs_nonneg _
            have hnn3 : 0 ≤ (n : ℝ) ^ (a 0 - 1) * |ε (n - k)| := mul_nonneg (pow_nonneg hn_pos.le _) hnn2
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hnn2) h2
              (pow_nonneg (Nat.cast_nonneg _) _) hnn3
        _ = (∑ m ∈ Finset.range n, |ε m|) / (n : ℝ) := by
            have hreidx : ∑ k ∈ Finset.Icc 1 n, (n : ℝ) ^ (a 0 - 1) * |ε (n - k)| * (n : ℝ) ^ B =
                (n : ℝ) ^ (a 0 - 1) * (n : ℝ) ^ B * ∑ m ∈ Finset.range n, |ε m| := by
              have hpull : ∀ k, (n : ℝ) ^ (a 0 - 1) * |ε (n - k)| * (n : ℝ) ^ B =
                  (n : ℝ) ^ (a 0 - 1) * (n : ℝ) ^ B * |ε (n - k)| := fun k => by ring
              simp_rw [hpull, ← Finset.mul_sum]
              congr 1
              refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
              · intro k hk
                have hk' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
              · intro k₁ hk₁ k₂ hk₂ h
                have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hk₁)
                have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hk₂)
                dsimp only at h
                omega
              · intro m hm
                have hm' := Finset.mem_range.mp (Finset.mem_coe.mp hm)
                refine ⟨n - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n m⟩), ?_⟩
                dsimp only; omega
              · intro k _; rfl
            rw [hreidx]
            have ha0 : 1 ≤ a 0 := ha 0
            have hpow : (n : ℝ) ^ (a 0 + B) = (n : ℝ) ^ (a 0 - 1) * (n : ℝ) ^ B * (n : ℝ) := by
              rw [← pow_add, ← pow_succ]
              congr 1; omega
            rw [hpow]
            have hne1 : (n : ℝ) ^ (a 0 - 1) ≠ 0 := by positivity
            have hne2 : (n : ℝ) ^ B ≠ 0 := by positivity
            field_simp [hne1, hne2, hn_pos.ne']
    have htotal := hmain_tendsto.add herr_tendsto
    rw [add_zero] at htotal
    refine htotal.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hsplit n, hsum_exp]
    simp_rw [hS_decomp]
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (k : ℝ) ^ (a 0 - 1) * ((C' + ε (n - k)) * ((n - k : ℕ) : ℝ) ^ B) =
          C' * ((k : ℝ) ^ (a 0 - 1) * ((n - k : ℕ) : ℝ) ^ B) +
          (k : ℝ) ^ (a 0 - 1) * ε (n - k) * ((n - k : ℕ) : ℝ) ^ B := fun k _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_div, ← Finset.mul_sum, mul_div_assoc]
    congr 1
    congr 1
    have hq_term : ∀ k ∈ Finset.Icc 1 n,
        q ((k : ℝ) / (n : ℝ)) / (n : ℝ) =
          (k : ℝ) ^ (a 0 - 1) * ((n - k : ℕ) : ℝ) ^ B / (n : ℝ) ^ (a 0 + B) := by
      intro k hk
      have hkle : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hsub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hkle]
        field_simp [hn_pos.ne']
      simp only [q, hsub, div_pow]
      have ha0 : 1 ≤ a 0 := ha 0
      have hpow : (n : ℝ) ^ (a 0 + B) = (n : ℝ) ^ (a 0 - 1) * (n : ℝ) ^ B * (n : ℝ) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [hpow]
      have hne1 : (n : ℝ) ^ (a 0 - 1) ≠ 0 := by positivity
      have hne2 : (n : ℝ) ^ B ≠ 0 := by positivity
      field_simp [hne1, hne2, hn_pos.ne']
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk => hq_term k hk

lemma pb_snExpect_distinct_orbits {n r : ℕ} (hn : 0 < n) (a : Fin r → ℕ) (ha : ∀ u, 1 ≤ a u) :
    snExpect (n := n) (fun σ =>
      ∑ ι : {ι : Fin r → {C : Finset (Fin n) // C ∈ pb_orbits σ} // Function.Injective ι},
        ∏ u : Fin r, (((ι.1 u).1.card : ℝ) / (n : ℝ)) ^ (a u)) =
      (∑ L ∈ pb_simplexFinset n r, ∏ u : Fin r, (L u : ℝ) ^ (a u - 1)) /
        (n : ℝ) ^ (∑ u : Fin r, a u) := by
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ ι : {ι : Fin r → {C : Finset (Fin n) // C ∈ pb_orbits σ} // Function.Injective ι},
        ∏ u : Fin r, (((ι.1 u).1.card : ℝ) / (n : ℝ)) ^ (a u)) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin n =>
          ∀ u v, u ≠ v → ¬ σ.SameCycle (x u) (x v)),
        ∏ u : Fin r, ((Function.minimalPeriod σ (x u) : ℝ) ^ (a u - 1))) /
        (n : ℝ) ^ (∑ u : Fin r, a u) := by
    intro σ
    rw [Finset.sum_div]
    -- Partition the x-sum by the injective orbit map ι u = pb_orbit σ (x u)
    let F : {ι : Fin r → {C : Finset (Fin n) // C ∈ pb_orbits σ} // Function.Injective ι} →
        Finset (Fin r → Fin n) := fun ι =>
      Fintype.piFinset fun u : Fin r => (ι.1 u).1
    have hF_disj : Set.PairwiseDisjoint
        (Finset.univ : Finset {ι : Fin r → {C : Finset (Fin n) // C ∈ pb_orbits σ} // Function.Injective ι}) F := by
      intro ι₁ _ ι₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      apply Subtype.ext; funext u; apply Subtype.ext
      have h1 : x u ∈ (ι₁.1 u).1 := (Fintype.mem_piFinset.mp hx₁) u
      have h2 : x u ∈ (ι₂.1 u).1 := (Fintype.mem_piFinset.mp hx₂) u
      rcases Finset.mem_image.mp (ι₁.1 u).2 with ⟨y₁, _, hy₁⟩
      rcases Finset.mem_image.mp (ι₂.1 u).2 with ⟨y₂, _, hy₂⟩
      rw [← hy₁] at h1 ⊢
      rw [← hy₂] at h2 ⊢
      exact (pb_orbit_eq_iff σ y₁ y₂).mpr (((pb_mem_orbit_iff σ y₁ (x u)).mp h1).trans
        ((pb_mem_orbit_iff σ y₂ (x u)).mp h2).symm)
    have hF_cover : Finset.univ.biUnion F =
        Finset.univ.filter (fun x : Fin r → Fin n => ∀ u v, u ≠ v → ¬ σ.SameCycle (x u) (x v)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, F, Fintype.mem_piFinset]
      constructor
      · rintro ⟨ι, hx⟩ u v hne hc
        apply hne
        apply ι.2
        apply Subtype.ext
        rcases Finset.mem_image.mp (ι.1 u).2 with ⟨y₁, _, hy₁⟩
        rcases Finset.mem_image.mp (ι.1 v).2 with ⟨y₂, _, hy₂⟩
        have h1 := hx u; have h2 := hx v
        rw [← hy₁] at h1 ⊢; rw [← hy₂] at h2 ⊢
        exact (pb_orbit_eq_iff σ y₁ y₂).mpr
          (((pb_mem_orbit_iff σ y₁ (x u)).mp h1).trans (hc.trans ((pb_mem_orbit_iff σ y₂ (x v)).mp h2).symm))
      · intro hdisj
        let ιfun : Fin r → {C : Finset (Fin n) // C ∈ pb_orbits σ} := fun u =>
          ⟨pb_orbit σ (x u), Finset.mem_image_of_mem _ (Finset.mem_univ (x u))⟩
        have hι_inj : Function.Injective ιfun := by
          intro u v h
          by_contra hne
          have h1 : pb_orbit σ (x u) = pb_orbit σ (x v) := congrArg Subtype.val h
          exact hdisj u v hne ((pb_orbit_eq_iff σ (x u) (x v)).mp h1)
        exact ⟨⟨ιfun, hι_inj⟩, fun u => (pb_mem_orbit_iff σ (x u) (x u)).mpr Equiv.Perm.SameCycle.rfl⟩
    rw [← hF_cover, Finset.sum_biUnion hF_disj]
    refine Finset.sum_congr rfl fun ι _ => ?_
    have hconst : ∀ x ∈ F ι,
        (∏ u : Fin r, (Function.minimalPeriod σ (x u) : ℝ) ^ (a u - 1)) / (n : ℝ) ^ (∑ u : Fin r, a u) =
        (∏ u : Fin r, ((ι.1 u).1.card : ℝ) ^ (a u - 1)) / (n : ℝ) ^ (∑ u : Fin r, a u) := by
      intro x hx
      congr 1
      refine Finset.prod_congr rfl fun u _ => ?_
      have hxu : x u ∈ (ι.1 u).1 := (Fintype.mem_piFinset.mp hx) u
      rcases Finset.mem_image.mp (ι.1 u).2 with ⟨y, _, hy⟩
      rw [← hy] at hxu ⊢
      rw [pb_orbit_card, pb_minimalPeriod_of_sameCycle σ ((pb_mem_orbit_iff σ y (x u)).mp hxu).symm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcardF : ((F ι).card : ℝ) = ∏ u : Fin r, ((ι.1 u).1.card : ℝ) := by
      simp [F, Fintype.card_piFinset, Nat.cast_prod]
    rw [hcardF, ← mul_div_assoc, ← Finset.prod_mul_distrib]
    have hpow_n : (n : ℝ) ^ (∑ u : Fin r, a u) = ∏ u : Fin r, (n : ℝ) ^ (a u) :=
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    rw [hpow_n, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [div_pow]
    congr 1
    conv_lhs => rw [← Nat.sub_add_cancel (ha u), pow_succ']
  unfold snExpect
  simp_rw [hinner]
  rw [← Finset.sum_div, div_div, mul_comm ((n : ℝ) ^ _), ← div_div]
  congr 1
  -- Group the double sum over (σ, x) by L u = minimalPeriod σ (x u)
  let G : (Fin r → ℕ) → Finset (Equiv.Perm (Fin n) × (Fin r → Fin n)) := fun L =>
    Finset.univ.filter fun p =>
      (∀ u v, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)) ∧
      (∀ u, Function.minimalPeriod p.1 (p.2 u) = L u)
  have hdouble : (∑ σ : Equiv.Perm (Fin n),
      ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin n => ∀ u v, u ≠ v → ¬ σ.SameCycle (x u) (x v)),
        ∏ u : Fin r, (Function.minimalPeriod σ (x u) : ℝ) ^ (a u - 1)) =
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) × (Fin r → Fin n) =>
          ∀ u v, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)),
        ∏ u : Fin r, (Function.minimalPeriod p.1 (p.2 u) : ℝ) ^ (a u - 1) := by
    simp_rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
  rw [hdouble]
  have hG_disj : Set.PairwiseDisjoint (pb_simplexFinset n r : Set (Fin r → ℕ)) G := by
    intro L₁ _ L₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    apply hne; funext u
    exact ((Finset.mem_filter.mp h1).2.2 u).symm.trans ((Finset.mem_filter.mp h2).2.2 u)
  have hG_cover : (pb_simplexFinset n r).biUnion G =
      Finset.univ.filter (fun p : Equiv.Perm (Fin n) × (Fin r → Fin n) =>
        ∀ u v, u ≠ v → ¬ p.1.SameCycle (p.2 u) (p.2 v)) := by
    ext ⟨σ, x⟩
    simp only [Finset.mem_biUnion, G, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hdisj, _⟩; exact hdisj
    · intro hdisj
      refine ⟨fun u => Function.minimalPeriod σ (x u), ?_, hdisj, fun _ => rfl⟩
      rw [pb_mem_simplexFinset]
      refine ⟨fun u => pb_minimalPeriod_pos σ (x u), ?_⟩
      have hdisj_orb : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r)) : Set (Fin r)) (fun u => pb_orbit σ (x u)) := by
        intro u _ v _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        exact hdisj u v hne (((pb_mem_orbit_iff σ (x u) z).mp hz₁).trans
          ((pb_mem_orbit_iff σ (x v) z).mp hz₂).symm)
      calc ∑ u : Fin r, Function.minimalPeriod σ (x u)
          = ∑ u : Fin r, (pb_orbit σ (x u)).card := Finset.sum_congr rfl fun u _ => (pb_orbit_card σ (x u)).symm
        _ = (Finset.univ.biUnion (fun u : Fin r => pb_orbit σ (x u))).card := (Finset.card_biUnion hdisj_orb).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Finset.card_fin n
  rw [← hG_cover, Finset.sum_biUnion hG_disj]
  have hG_sum : ∀ L ∈ pb_simplexFinset n r,
      ∑ p ∈ G L, ∏ u : Fin r, (Function.minimalPeriod p.1 (p.2 u) : ℝ) ^ (a u - 1) =
        (n.factorial : ℝ) * ∏ u : Fin r, (L u : ℝ) ^ (a u - 1) := by
    intro L hL
    have hconst : ∀ p ∈ G L,
        ∏ u : Fin r, (Function.minimalPeriod p.1 (p.2 u) : ℝ) ^ (a u - 1) =
        ∏ u : Fin r, (L u : ℝ) ^ (a u - 1) := by
      intro p hp
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [(Finset.mem_filter.mp hp).2.2 u]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hLmem := pb_mem_simplexFinset.mp hL
    have hcard : (G L).card = n.factorial := by
      rw [← pb_sn_marked_orbit_card L hLmem.1 hLmem.2, Fintype.card_subtype]
    exact_mod_cast hcard
  rw [Finset.sum_congr rfl hG_sum, ← Finset.mul_sum]
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hnf]

lemma pb_snExpect_mono_tendsto
    {Θ : Type} [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPgem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (l : List ℕ) :
    Filter.Tendsto (fun n : ℕ => snExpect (n := n) (pb_snMono l))
      Filter.atTop (nhds (∫ θ, pb_mono l (P θ) ∂ν)) := by
  rw [pb_integral_mono_pd1 ν U P hU hU01 hUcdf hPgem l]
  have hexp_sn : ∀ n : ℕ, 0 < n →
      snExpect (n := n) (pb_snMono l) =
        ∑ r ∈ Finset.range (l.length + 1), (1 / (r.factorial : ℝ)) *
          ∑ π : {π : Fin l.length → Fin r // Function.Surjective π},
            (∑ L ∈ pb_simplexFinset n r,
                ∏ u : Fin r, (L u : ℝ) ^ ((∑ s : Fin l.length with π.1 s = u, (l[s] + 1)) - 1)) /
              (n : ℝ) ^ (∑ u : Fin r, ∑ s : Fin l.length with π.1 s = u, (l[s] + 1)) := by
    intro n hn
    have hpt : ∀ σ : Equiv.Perm (Fin n),
        pb_snMono l σ =
          ∑ r ∈ Finset.range (l.length + 1), (1 / (r.factorial : ℝ)) *
            ∑ π : {π : Fin l.length → Fin r // Function.Surjective π},
              ∑ ι : {ι : Fin r → {C : Finset (Fin n) // C ∈ pb_orbits σ} // Function.Injective ι},
                ∏ u : Fin r, (((ι.1 u).1.card : ℝ) / (n : ℝ)) ^
                  (∑ s : Fin l.length with π.1 s = u, (l[s] + 1)) := by
      intro σ
      have h1 : pb_snMono l σ =
          ∏ s : Fin l.length, ∑' C : {C : Finset (Fin n) // C ∈ pb_orbits σ},
            (((C.1.card : ℝ) / (n : ℝ)) ^ (l[s] + 1)) := by
        unfold pb_snMono
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [pb_snP_eq_sum_orbits hn (by omega) σ, tsum_fintype, ← Finset.sum_coe_sort (pb_orbits σ)]
      rw [h1]
      have h2 := (pb_prod_tsum_surj (α := {C : Finset (Fin n) // C ∈ pb_orbits σ})
        (fun s : Fin l.length => l[s] + 1)
        (fun C => (C.1.card : ℝ) / (n : ℝ))
        (fun C => by positivity)
        (fun _ => (hasSum_fintype _).summable)).2
      rw [h2]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [tsum_fintype]
    unfold snExpect
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ => ?_
    have ha : ∀ u : Fin r, 1 ≤ ∑ s : Fin l.length with π.1 s = u, (l[s] + 1) := by
      intro u
      obtain ⟨s₀, hs₀⟩ := π.2 u
      have hm : s₀ ∈ Finset.univ.filter (fun s : Fin l.length => π.1 s = u) := by simp [hs₀]
      have hle := Finset.single_le_sum (f := fun s : Fin l.length => l[s] + 1)
        (fun _ _ => Nat.zero_le _) hm
      omega
    exact pb_snExpect_distinct_orbits hn _ ha
  have hlim : Filter.Tendsto
      (fun n : ℕ =>
        ∑ r ∈ Finset.range (l.length + 1), (1 / (r.factorial : ℝ)) *
          ∑ π : {π : Fin l.length → Fin r // Function.Surjective π},
            (∑ L ∈ pb_simplexFinset n r,
                ∏ u : Fin r, (L u : ℝ) ^ ((∑ s : Fin l.length with π.1 s = u, (l[s] + 1)) - 1)) /
              (n : ℝ) ^ (∑ u : Fin r, ∑ s : Fin l.length with π.1 s = u, (l[s] + 1)))
      Filter.atTop
      (nhds (∑ r ∈ Finset.range (l.length + 1), (1 / (r.factorial : ℝ)) *
        ∑ π : {π : Fin l.length → Fin r // Function.Surjective π},
          (∏ u : Fin r, (((∑ s : Fin l.length with π.1 s = u, (l[s] + 1)) - 1).factorial : ℝ)) /
            ((∑ u : Fin r, ∑ s : Fin l.length with π.1 s = u, (l[s] + 1)).factorial : ℝ))) := by
    refine pb_tendsto_finset_sum _ _ _ fun r _ => Filter.Tendsto.const_mul _ ?_
    refine pb_tendsto_finset_sum _ _ _ fun π _ => ?_
    refine pb_simplex_sum_tendsto _ fun u => ?_
    obtain ⟨s₀, hs₀⟩ := π.2 u
    have hm : s₀ ∈ Finset.univ.filter (fun s : Fin l.length => π.1 s = u) := by simp [hs₀]
    have hle := Finset.single_le_sum (f := fun s : Fin l.length => l[s] + 1)
      (fun _ _ => Nat.zero_le _) hm
    omega
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (hexp_sn n hn).symm

/-! ### Section 5: Simplex properties, sortSeq invariance, and split/merge sequences -/

def pb_isSimplex (x : YSeq) : Prop :=
  (∀ i, 0 ≤ x i) ∧ Summable x ∧ ∑' i, x i = 1

lemma pb_isSimplex_le_one {x : YSeq} (hx : pb_isSimplex x) (i : ℕ) : x i ≤ 1 := by
  calc x i ≤ ∑' j, x j := hx.2.1.le_tsum i (fun j _ => hx.1 j)
    _ = 1 := hx.2.2

lemma pb_isSimplex_pow_summable {x : YSeq} (hx : pb_isSimplex x) {d : ℕ} (hd : 1 ≤ d) :
    Summable (fun i => (x i) ^ d) := by
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (hx.1 i) d) (fun i => ?_) hx.2.1
  rw [← Nat.sub_add_cancel hd, pow_succ]
  calc (x i) ^ (d - 1) * x i ≤ 1 * x i :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (hx.1 i) (pb_isSimplex_le_one hx i)) (hx.1 i)
    _ = x i := one_mul _

lemma pb_psum_le_one {x : YSeq} (hx : pb_isSimplex x) {d : ℕ} (hd : 1 ≤ d) :
    pb_psum d x ≤ 1 := by
  unfold pb_psum
  calc ∑' i, (x i) ^ d ≤ ∑' i, x i := by
        refine Summable.tsum_le_tsum (fun i => ?_) (pb_isSimplex_pow_summable hx hd) hx.2.1
        rw [← Nat.sub_add_cancel hd, pow_succ]
        calc (x i) ^ (d - 1) * x i ≤ 1 * x i :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (hx.1 i) (pb_isSimplex_le_one hx i)) (hx.1 i)
          _ = x i := one_mul _
    _ = 1 := hx.2.2

lemma pb_psum_nonneg {x : YSeq} (hx : pb_isSimplex x) (d : ℕ) :
    0 ≤ pb_psum d x :=
  tsum_nonneg fun i => pow_nonneg (hx.1 i) d

lemma pb_mono_nonneg {x : YSeq} (hx : pb_isSimplex x) (l : List ℕ) :
    0 ≤ pb_mono l x :=
  Finset.prod_nonneg fun s _ => pb_psum_nonneg hx _

lemma pb_mono_le_one {x : YSeq} (hx : pb_isSimplex x) (l : List ℕ) :
    pb_mono l x ≤ 1 :=
  Finset.prod_le_one₀ (fun s _ => pb_psum_nonneg hx _) (fun s _ => pb_psum_le_one hx (by omega))

lemma pb_sortSeq_tsum_eq {x : YSeq} (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : Summable x) :
    (∀ n, 0 ≤ sortSeq x n) ∧
    ∀ (φ : ℝ → ℝ), φ 0 = 0 → (∀ t, 0 ≤ t → 0 ≤ φ t) → Summable (fun i => φ (x i)) →
      Summable (fun n => φ (sortSeq x n)) ∧ ∑' n, φ (sortSeq x n) = ∑' i, φ (x i) := by
  have htend : Filter.Tendsto x Filter.atTop (nhds 0) := hx_sum.tendsto_atTop_zero
  have hge_fin : ∀ t : ℝ, 0 < t → {k : ℕ | t ≤ x k}.Finite := by
    intro t ht
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend t ht
    refine (Finset.range N).finite_toSet.subset fun k hk => ?_
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have h1 := hN k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nn k)] at h1
    have hk' : t ≤ x k := hk
    linarith
  let lt_x : ℕ → ℕ → Prop := fun i j => x j < x i ∨ (x j = x i ∧ i < j)
  have hlt_irrefl : ∀ i, ¬ lt_x i i := by
    intro i h; rcases h with h1 | ⟨_, h2⟩ <;> [exact lt_irrefl _ h1; exact lt_irrefl _ h2]
  have hlt_trans : ∀ {i j k}, lt_x i j → lt_x j k → lt_x i k := by
    intro i j k hij hjk
    rcases hij with h1 | ⟨h1, h2⟩ <;> rcases hjk with h3 | ⟨h3, h4⟩
    · left; exact lt_trans h3 h1
    · left; linarith
    · left; linarith
    · right; exact ⟨by linarith, lt_trans h2 h4⟩
  have hlt_tri : ∀ i j, lt_x i j ∨ i = j ∨ lt_x j i := by
    intro i j
    rcases lt_trichotomy (x j) (x i) with h | h | h
    · left; left; exact h
    · rcases lt_trichotomy i j with h2 | h2 | h2
      · left; right; exact ⟨h, h2⟩
      · right; left; exact h2
      · right; right; right; exact ⟨h.symm, h2⟩
    · right; right; left; exact h
  let posSet : Set ℕ := {k : ℕ | 0 < x k}
  let pred : ℕ → Set ℕ := fun k => {j : ℕ | lt_x j k}
  have hpred_sub : ∀ {k}, k ∈ posSet → pred k ⊆ {j : ℕ | x k ≤ x j} := by
    intro k _ j hj
    rcases hj with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  have hpred_fin : ∀ {k}, k ∈ posSet → (pred k).Finite := fun {k} hk =>
    (hge_fin (x k) hk).subset (hpred_sub hk)
  have hpred_pos : ∀ {k}, k ∈ posSet → pred k ⊆ posSet := fun {k} hk j hj =>
    show 0 < x j from lt_of_lt_of_le hk (hpred_sub hk hj)
  let rank : posSet → ℕ := fun k => (pred k.1).ncard
  have hrank_lt : ∀ {i j : posSet}, lt_x i.1 j.1 → rank i < rank j := by
    intro i j hij
    refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun z hz => hlt_trans hz hij, ?_⟩)
      (hpred_fin j.2)
    intro heq
    have hi : i.1 ∈ pred j.1 := hij
    rw [← heq] at hi
    exact hlt_irrefl i.1 hi
  have hrank_inj : Function.Injective rank := by
    intro i j h
    rcases hlt_tri i.1 j.1 with h1 | h1 | h1
    · exact absurd h (ne_of_lt (hrank_lt h1))
    · exact Subtype.ext h1
    · exact absurd h (ne_of_gt (hrank_lt h1))
  have hrank_anti : ∀ {i j : posSet}, rank i ≤ rank j → x j.1 ≤ x i.1 := by
    intro i j hle
    rcases hlt_tri i.1 j.1 with h1 | h1 | h1
    · rcases h1 with h2 | ⟨h2, _⟩ <;> linarith
    · rw [h1]
    · exact absurd (hrank_lt h1) (not_lt.mpr hle)
  have hrank_le_iff : ∀ {i j : posSet}, rank i ≤ rank j ↔ i = j ∨ lt_x i.1 j.1 := by
    intro i j
    constructor
    · intro hle
      rcases hlt_tri i.1 j.1 with h1 | h1 | h1
      · right; exact h1
      · left; exact Subtype.ext h1
      · exact absurd (hrank_lt h1) (not_lt.mpr hle)
    · rintro (rfl | h1)
      · exact le_rfl
      · exact (hrank_lt h1).le
  have hbdd : ∀ n, BddAbove {t : ℝ | 0 < t ∧ ∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)} := by
    intro n
    refine ⟨∑' i, x i, ?_⟩
    rintro t ⟨_, e, _, he⟩
    exact le_trans (he 0) (hx_sum.le_tsum (e 0) fun i _ => hx_nn i)
  have hsort_nn : ∀ n, 0 ≤ sortSeq x n := by
    intro n
    unfold sortSeq
    by_cases hne : ({t : ℝ | 0 < t ∧ ∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}).Nonempty
    · obtain ⟨t, ht⟩ := hne
      exact le_trans ht.1.le (le_csSup (hbdd n) ht)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  refine ⟨hsort_nn, fun φ hφ0 hφnn hφsum => ?_⟩
  by_cases hfin : posSet.Finite
  · haveI : Fintype posSet := hfin.fintype
    let F := hfin.toFinset
    let M := F.card
    have hmemF : ∀ k, k ∈ F ↔ k ∈ posSet := fun k => Set.Finite.mem_toFinset hfin
    have hrank_lt_M : ∀ k : posSet, rank k < M := by
      intro k
      have hsub : pred k.1 ⊂ posSet :=
        Set.ssubset_iff_subset_ne.mpr ⟨hpred_pos k.2, fun heq => by
          have hk : k.1 ∈ pred k.1 := by rw [heq]; exact k.2
          exact hlt_irrefl k.1 hk⟩
      have hlt := Set.ncard_lt_ncard hsub hfin
      have hcardM : posSet.ncard = M := by
        rw [Set.ncard_eq_toFinset_card posSet hfin]
      change (pred k.1).ncard < M
      omega
    let rankFin : posSet → Fin M := fun k => ⟨rank k, hrank_lt_M k⟩
    have hrankFin_inj : Function.Injective rankFin := fun i j h => hrank_inj (Fin.mk.inj h)
    have hcard_pos : Fintype.card posSet = M := by
      have : Fintype.card posSet = Fintype.card F :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun k => (hmemF k).symm)
      rw [this, Fintype.card_coe]
    have hrankFin_bij : Function.Bijective rankFin :=
      (Fintype.bijective_iff_injective_and_card rankFin).mpr ⟨hrankFin_inj, by rw [hcard_pos, Fintype.card_fin]⟩
    let e : Fin M ≃ posSet := (Equiv.ofBijective rankFin hrankFin_bij).symm
    have he_rank : ∀ m : Fin M, rank (e m) = m.val := by
      intro m
      have h1 : rankFin (e m) = m := Equiv.apply_symm_apply (Equiv.ofBijective rankFin hrankFin_bij) m
      exact congrArg Fin.val h1
    have hsort_eq : ∀ n : ℕ, sortSeq x n = if hn : n < M then x (e ⟨n, hn⟩).1 else 0 := by
      intro n
      unfold sortSeq
      split_ifs with hn
      · refine le_antisymm ?_ ?_
        · refine Real.sSup_le ?_ (hx_nn _)
          rintro t ⟨htpos, f, hf_inj, hf_le⟩
          have hf_pos : ∀ i : Fin (n + 1), f i ∈ posSet := fun i => lt_of_lt_of_le htpos (hf_le i)
          have hex : ∃ i : Fin (n + 1), n ≤ rank ⟨f i, hf_pos i⟩ := by
            by_contra hall
            push Not at hall
            let g : Fin (n + 1) → Fin n := fun i => ⟨rank ⟨f i, hf_pos i⟩, hall i⟩
            have hg_inj : Function.Injective g := fun i₁ i₂ h =>
              hf_inj (congrArg Subtype.val (hrank_inj (Fin.mk.inj h)))
            have hcard := Fintype.card_le_of_injective g hg_inj
            simp only [Fintype.card_fin] at hcard
            omega
          obtain ⟨i₀, hi₀⟩ := hex
          have hle : rank (e ⟨n, hn⟩) ≤ rank ⟨f i₀, hf_pos i₀⟩ := by rw [he_rank]; exact hi₀
          exact le_trans (hf_le i₀) (hrank_anti hle)
        · refine le_csSup (hbdd n) ⟨(e ⟨n, hn⟩).2, fun i : Fin (n + 1) => (e ⟨i.val, by omega⟩).1,
            fun i₁ i₂ h => Fin.ext (Fin.mk.inj (e.injective (Subtype.ext h))), fun i => ?_⟩
          have hle : rank (e ⟨i.val, by omega⟩) ≤ rank (e ⟨n, hn⟩) := by
            rw [he_rank, he_rank]; exact Nat.le_of_lt_succ i.isLt
          exact hrank_anti hle
      · have hempty : {t : ℝ | 0 < t ∧ ∃ f : Fin (n + 1) → ℕ, Function.Injective f ∧ ∀ i, t ≤ x (f i)} = ∅ := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
          intro htpos f hf_inj hf_le
          let g : Fin (n + 1) → posSet := fun i => ⟨f i, lt_of_lt_of_le htpos (hf_le i)⟩
          have hg_inj : Function.Injective g := fun i₁ i₂ h => hf_inj (congrArg Subtype.val h)
          have hcard := Fintype.card_le_of_injective g hg_inj
          rw [Fintype.card_fin, hcard_pos] at hcard
          omega
        rw [hempty, Real.sSup_empty]
    have hsum_sort : HasSum (fun n : ℕ => φ (sortSeq x n)) (∑ m : Fin M, φ (x (e m).1)) := by
      have h1 : HasSum (fun m : Fin M => φ (x (e m).1)) (∑ m : Fin M, φ (x (e m).1)) := hasSum_fintype _
      rw [← Fin.val_injective.hasSum_iff (f := fun n : ℕ => φ (sortSeq x n))]
      · convert h1 using 1
        funext m; simp [hsort_eq m.val, m.isLt]
      · intro n hn
        have hge : ¬ n < M := fun hlt => hn ⟨⟨n, hlt⟩, rfl⟩
        simp [hsort_eq n, hge, hφ0]
    have hsum_x : HasSum (fun i : ℕ => φ (x i)) (∑ m : Fin M, φ (x (e m).1)) := by
      have h1 : HasSum (fun k : posSet => φ (x k.1)) (∑ m : Fin M, φ (x (e m).1)) := by
        rw [Equiv.sum_comp e (fun k : posSet => φ (x k.1))]
        exact hasSum_fintype _
      rw [← Subtype.val_injective.hasSum_iff (f := fun i : ℕ => φ (x i))]
      · exact h1
      · intro i hi
        have hnotpos : ¬ 0 < x i := fun hp => hi ⟨⟨i, hp⟩, rfl⟩
        have hxi0 : x i = 0 := le_antisymm (not_lt.mp hnotpos) (hx_nn i)
        rw [hxi0, hφ0]
    exact ⟨hsum_sort.summable, hsum_sort.tsum_eq.trans hsum_x.tsum_eq.symm⟩
  · -- posSet is infinite: rank : posSet → ℕ is bijective!
    have hinf : posSet.Infinite := hfin
    have hrank_surj : Function.Surjective rank := by
      intro m
      obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (m + 2)
      have hex : ∃ k, ∃ hk : k ∈ S, m < rank ⟨k, hS_sub hk⟩ := by
        by_contra hall
        push Not at hall
        let g : S → Fin (m + 1) := fun k => ⟨rank ⟨k.1, hS_sub k.2⟩, Nat.lt_succ_of_le (hall k.1 k.2)⟩
        have hg_inj : Function.Injective g := fun k₁ k₂ h =>
          Subtype.ext (congrArg (Subtype.val : posSet → ℕ) (hrank_inj (Fin.mk.inj h)))
        have hcard := Fintype.card_le_of_injective g hg_inj
        rw [Fintype.card_coe, hS_card, Fintype.card_fin] at hcard
        omega
      obtain ⟨k₀, hk₀S, hk₀_gt⟩ := hex
      let k₀' : posSet := ⟨k₀, hS_sub hk₀S⟩
      let P_fin := (hpred_fin k₀'.2).toFinset
      have hP_card : P_fin.card = rank k₀' := by
        simp only [P_fin, rank, Set.ncard_eq_toFinset_card _ (hpred_fin k₀'.2)]
      let g : P_fin → Fin (rank k₀') := fun j =>
        ⟨rank ⟨j.1, hpred_pos k₀'.2 ((Set.Finite.mem_toFinset _).mp j.2)⟩,
          hrank_lt ((Set.Finite.mem_toFinset _).mp j.2)⟩
      have hg_inj : Function.Injective g := fun j₁ j₂ h =>
        Subtype.ext (congrArg (Subtype.val : posSet → ℕ) (hrank_inj (Fin.mk.inj h)))
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [Fintype.card_coe, hP_card, Fintype.card_fin]⟩
      obtain ⟨j, hj⟩ := hg_bij.2 ⟨m, hk₀_gt⟩
      exact ⟨⟨j.1, hpred_pos k₀'.2 ((Set.Finite.mem_toFinset _).mp j.2)⟩, congrArg Fin.val hj⟩
    let e : ℕ ≃ posSet := (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩).symm
    have he_rank : ∀ n : ℕ, rank (e n) = n := fun n =>
      Equiv.apply_symm_apply (Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩) n
    have hsort_eq : ∀ n : ℕ, sortSeq x n = x (e n).1 := by
      intro n
      unfold sortSeq
      refine le_antisymm ?_ ?_
      · refine Real.sSup_le ?_ (hx_nn _)
        rintro t ⟨htpos, f, hf_inj, hf_le⟩
        have hf_pos : ∀ i : Fin (n + 1), f i ∈ posSet := fun i => lt_of_lt_of_le htpos (hf_le i)
        have hex : ∃ i : Fin (n + 1), n ≤ rank ⟨f i, hf_pos i⟩ := by
          by_contra hall
          push Not at hall
          let g : Fin (n + 1) → Fin n := fun i => ⟨rank ⟨f i, hf_pos i⟩, hall i⟩
          have hg_inj : Function.Injective g := fun i₁ i₂ h =>
            hf_inj (congrArg Subtype.val (hrank_inj (Fin.mk.inj h)))
          have hcard := Fintype.card_le_of_injective g hg_inj
          simp only [Fintype.card_fin] at hcard
          omega
        obtain ⟨i₀, hi₀⟩ := hex
        have hle : rank (e n) ≤ rank ⟨f i₀, hf_pos i₀⟩ := by rw [he_rank]; exact hi₀
        exact le_trans (hf_le i₀) (hrank_anti hle)
      · refine le_csSup (hbdd n) ⟨(e n).2, fun i : Fin (n + 1) => (e i.val).1,
          fun i₁ i₂ h => Fin.ext (e.injective (Subtype.ext h)), fun i => ?_⟩
        have hle : rank (e i.val) ≤ rank (e n) := by rw [he_rank, he_rank]; exact Nat.le_of_lt_succ i.isLt
        exact hrank_anti hle
    have hsum_pos : HasSum (fun k : posSet => φ (x k.1)) (∑' i, φ (x i)) := by
      change HasSum ((fun i => φ (x i)) ∘ Subtype.val) (∑' i, φ (x i))
      rw [Subtype.val_injective.hasSum_iff]
      · exact hφsum.hasSum
      · intro i hi
        have hnotpos : ¬ 0 < x i := fun hp => hi ⟨⟨i, hp⟩, rfl⟩
        have hxi0 : x i = 0 := le_antisymm (not_lt.mp hnotpos) (hx_nn i)
        rw [hxi0, hφ0]
    have hsum_sort : HasSum (fun n : ℕ => φ (sortSeq x n)) (∑' i, φ (x i)) := by
      have h1 := (e.hasSum_iff (f := fun k : posSet => φ (x k.1))).mpr hsum_pos
      exact h1.congr_fun fun n => by simp [hsort_eq n]
    exact ⟨hsum_sort.summable, hsum_sort.tsum_eq⟩

lemma pb_sortSeq_isSimplex {x : YSeq} (hx : pb_isSimplex x) : pb_isSimplex (sortSeq x) := by
  have h := pb_sortSeq_tsum_eq hx.1 hx.2.1
  have h1 := h.2 id rfl (fun _ ht => ht) hx.2.1
  exact ⟨h.1, h1.1, h1.2.trans hx.2.2⟩

lemma pb_psum_sortSeq {x : YSeq} (hx : pb_isSimplex x) {d : ℕ} (hd : 1 ≤ d) :
    pb_psum d (sortSeq x) = pb_psum d x := by
  have h := pb_sortSeq_tsum_eq hx.1 hx.2.1
  have h1 := h.2 (fun t => t ^ d) (zero_pow (by omega)) (fun t ht => pow_nonneg ht d)
    (pb_isSimplex_pow_summable hx hd)
  exact h1.2

lemma pb_mono_sortSeq {x : YSeq} (hx : pb_isSimplex x) (l : List ℕ) :
    pb_mono l (sortSeq x) = pb_mono l x := by
  unfold pb_mono
  exact Finset.prod_congr rfl fun s _ => pb_psum_sortSeq hx (by omega)

def pb_splitSeq (x : YSeq) (i : ℕ) (t : ℝ) : YSeq :=
  fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)

def pb_mergeSeq (x : YSeq) (i j : ℕ) : YSeq :=
  fun k => if k = i then x i + x j else if k = j then 0 else x k

lemma pb_tsum_splitSeq_comp {x : YSeq} (hx_sum : ∀ d, 1 ≤ d → Summable (fun k => (x k) ^ d))
    (i : ℕ) (t : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    Summable (fun k => (pb_splitSeq x i t k) ^ d) ∧
    ∑' k, (pb_splitSeq x i t k) ^ d =
      (∑' k, (x k) ^ d) + (t ^ d + (1 - t) ^ d - 1) * (x i) ^ d := by
  let g : ℕ → ℝ := fun m => if m = i then ((1 - t) * x i) ^ d else (x m) ^ d
  have hg_diff : ∀ m, g m = (x m) ^ d + (if m = i then ((1 - t) * x i) ^ d - (x i) ^ d else 0) := by
    intro m; simp only [g]; split_ifs with h <;> [rw [h]; skip] <;> ring
  have hsingle : HasSum (fun m : ℕ => if m = i then ((1 - t) * x i) ^ d - (x i) ^ d else 0)
      (((1 - t) * x i) ^ d - (x i) ^ d) := hasSum_ite_eq i _
  have hg_hasSum : HasSum g ((∑' k, (x k) ^ d) + (((1 - t) * x i) ^ d - (x i) ^ d)) := by
    have h1 := (hx_sum d hd).hasSum.add hsingle
    exact h1.congr_fun fun m => hg_diff m
  have hshift : HasSum (fun k => (pb_splitSeq x i t k) ^ d)
      ((t * x i) ^ d + ((∑' k, (x k) ^ d) + (((1 - t) * x i) ^ d - (x i) ^ d))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pb_splitSeq, ↓reduceIte, Nat.add_sub_cancel]
    have hfun : (fun k : ℕ => (if k + 1 = 0 then t * x i else if k = i then (1 - t) * x i else x k) ^ d) = g := by
      funext k
      simp only [Nat.succ_ne_zero, ↓reduceIte, g]
      split_ifs <;> rfl
    rw [hfun]
    convert hg_hasSum using 1
    ring
  refine ⟨hshift.summable, ?_⟩
  rw [hshift.tsum_eq, mul_pow, mul_pow]
  ring

lemma pb_splitSeq_isSimplex {x : YSeq} (hx : pb_isSimplex x) (i : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : pb_isSimplex (pb_splitSeq x i t) := by
  have h1 := pb_tsum_splitSeq_comp (fun d hd => pb_isSimplex_pow_summable hx hd) i t (le_refl 1)
  refine ⟨fun k => ?_, by simpa using h1.1, ?_⟩
  · unfold pb_splitSeq
    split_ifs
    · exact mul_nonneg ht.1 (hx.1 i)
    · exact mul_nonneg (by linarith [ht.2]) (hx.1 i)
    · exact hx.1 _
  · have h2 : ∑' k, pb_splitSeq x i t k = (∑' k, x k) + (t + (1 - t) - 1) * x i := by
      simpa using h1.2
    rw [h2, hx.2.2]
    ring

lemma pb_psum_splitSeq {x : YSeq} (hx : pb_isSimplex x) (i : ℕ) (t : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    pb_psum d (pb_splitSeq x i t) = pb_psum d x + (t ^ d + (1 - t) ^ d - 1) * (x i) ^ d :=
  (pb_tsum_splitSeq_comp (fun m hm => pb_isSimplex_pow_summable hx hm) i t hd).2

lemma pb_tsum_mergeSeq_comp {x : YSeq} (hx_sum : ∀ d, 1 ≤ d → Summable (fun k => (x k) ^ d))
    {i j : ℕ} (hij : i ≠ j) {d : ℕ} (hd : 1 ≤ d) :
    Summable (fun k => (pb_mergeSeq x i j k) ^ d) ∧
    ∑' k, (pb_mergeSeq x i j k) ^ d =
      (∑' k, (x k) ^ d) + ((x i + x j) ^ d - (x i) ^ d - (x j) ^ d) := by
  have hdiff : ∀ k : ℕ, (pb_mergeSeq x i j k) ^ d =
      (x k) ^ d + (if k = i then (x i + x j) ^ d - (x i) ^ d else 0) +
      (if k = j then -(x j) ^ d else 0) := by
    intro k
    unfold pb_mergeSeq
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki, zero_pow (by omega : d ≠ 0)]
      · simp [hki, hkj]
  have h1 := ((hx_sum d hd).hasSum.add (hasSum_ite_eq i ((x i + x j) ^ d - (x i) ^ d))).add
    (hasSum_ite_eq j (-(x j) ^ d))
  have h2 := h1.congr_fun fun k => hdiff k
  refine ⟨h2.summable, ?_⟩
  rw [h2.tsum_eq]
  ring

lemma pb_mergeSeq_isSimplex {x : YSeq} (hx : pb_isSimplex x) {i j : ℕ} (hij : i ≠ j) :
    pb_isSimplex (pb_mergeSeq x i j) := by
  have h1 := pb_tsum_mergeSeq_comp (fun d hd => pb_isSimplex_pow_summable hx hd) hij (le_refl 1)
  refine ⟨fun k => ?_, by simpa using h1.1, ?_⟩
  · unfold pb_mergeSeq
    split_ifs
    · exact add_nonneg (hx.1 i) (hx.1 j)
    · exact le_rfl
    · exact hx.1 k
  · have h2 : ∑' k, pb_mergeSeq x i j k = (∑' k, x k) + ((x i + x j) - x i - x j) := by
      simpa using h1.2
    rw [h2, hx.2.2]
    ring

lemma pb_psum_mergeSeq {x : YSeq} (hx : pb_isSimplex x) {i j : ℕ} (hij : i ≠ j)
    {d : ℕ} (hd : 1 ≤ d) :
    pb_psum d (pb_mergeSeq x i j) = pb_psum d x + ((x i + x j) ^ d - (x i) ^ d - (x j) ^ d) :=
  (pb_tsum_mergeSeq_comp (fun m hm => pb_isSimplex_pow_summable hx hm) hij hd).2

/-! ### Section 6: Power-sum algebra for splitMergeK and snTransp -/

abbrev pb_Lin := List (ℝ × List ℕ)

def pb_evalY (E : pb_Lin) (x : YSeq) : ℝ :=
  (E.map fun p => p.1 * pb_mono p.2 x).sum

def pb_evalSn {n : ℕ} (E : pb_Lin) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (E.map fun p => p.1 * pb_snMono p.2 σ).sum

def pb_mulLin (E₁ E₂ : pb_Lin) : pb_Lin :=
  E₁.flatMap fun p₁ => E₂.map fun p₂ => (p₁.1 * p₂.1, p₁.2 ++ p₂.2)

def pb_linNorm (E : pb_Lin) : ℝ :=
  (E.map fun p => |p.1|).sum

lemma pb_linNorm_nonneg (E : pb_Lin) : 0 ≤ pb_linNorm E := by
  induction E with
  | nil => simp [pb_linNorm]
  | cons p rest ih =>
    simp only [pb_linNorm, List.map_cons, List.sum_cons]
    exact add_nonneg (abs_nonneg _) ih

lemma pb_mono_nil (x : YSeq) : pb_mono [] x = 1 := by
  simp [pb_mono]

lemma pb_mono_cons (e : ℕ) (l : List ℕ) (x : YSeq) :
    pb_mono (e :: l) x = pb_psum (e + 1) x * pb_mono l x := by
  unfold pb_mono
  simp only [List.length_cons, Fin.prod_univ_succ]
  rfl

lemma pb_mono_append (l₁ l₂ : List ℕ) (x : YSeq) :
    pb_mono (l₁ ++ l₂) x = pb_mono l₁ x * pb_mono l₂ x := by
  induction l₁ with
  | nil => simp [pb_mono_nil]
  | cons e rest ih =>
    simp only [List.cons_append, pb_mono_cons, ih, mul_assoc]

lemma pb_snMono_nil {n : ℕ} (σ : Equiv.Perm (Fin n)) : pb_snMono [] σ = 1 := by
  simp [pb_snMono]

lemma pb_snMono_cons {n : ℕ} (e : ℕ) (l : List ℕ) (σ : Equiv.Perm (Fin n)) :
    pb_snMono (e :: l) σ = pb_snP (e + 1) σ * pb_snMono l σ := by
  unfold pb_snMono
  simp only [List.length_cons, Fin.prod_univ_succ]
  rfl

lemma pb_snMono_append {n : ℕ} (l₁ l₂ : List ℕ) (σ : Equiv.Perm (Fin n)) :
    pb_snMono (l₁ ++ l₂) σ = pb_snMono l₁ σ * pb_snMono l₂ σ := by
  induction l₁ with
  | nil => simp [pb_snMono_nil]
  | cons e rest ih =>
    simp only [List.cons_append, pb_snMono_cons, ih, mul_assoc]

lemma pb_evalY_append (E₁ E₂ : pb_Lin) (x : YSeq) :
    pb_evalY (E₁ ++ E₂) x = pb_evalY E₁ x + pb_evalY E₂ x := by
  simp [pb_evalY]

lemma pb_evalSn_append {n : ℕ} (E₁ E₂ : pb_Lin) (σ : Equiv.Perm (Fin n)) :
    pb_evalSn (E₁ ++ E₂) σ = pb_evalSn E₁ σ + pb_evalSn E₂ σ := by
  simp [pb_evalSn]

lemma pb_evalY_mulLin (E₁ E₂ : pb_Lin) (x : YSeq) :
    pb_evalY (pb_mulLin E₁ E₂) x = pb_evalY E₁ x * pb_evalY E₂ x := by
  induction E₁ with
  | nil => simp [pb_mulLin, pb_evalY]
  | cons p rest ih =>
    have h1 : pb_evalY (E₂.map fun p₂ => (p.1 * p₂.1, p.2 ++ p₂.2)) x =
        (p.1 * pb_mono p.2 x) * pb_evalY E₂ x := by
      clear ih
      induction E₂ with
      | nil => simp [pb_evalY]
      | cons q rest2 ih2 =>
        simp only [List.map_cons, pb_evalY, List.sum_cons, pb_mono_append] at ih2 ⊢
        linarith
    have hstep : pb_evalY (pb_mulLin (p :: rest) E₂) x =
        pb_evalY (E₂.map fun p₂ => (p.1 * p₂.1, p.2 ++ p₂.2)) x + pb_evalY (pb_mulLin rest E₂) x := by
      simp only [pb_mulLin, List.flatMap_cons, pb_evalY_append]
    rw [hstep, h1, ih]
    simp only [pb_evalY, List.map_cons, List.sum_cons]
    ring

lemma pb_evalSn_mulLin {n : ℕ} (E₁ E₂ : pb_Lin) (σ : Equiv.Perm (Fin n)) :
    pb_evalSn (pb_mulLin E₁ E₂) σ = pb_evalSn E₁ σ * pb_evalSn E₂ σ := by
  induction E₁ with
  | nil => simp [pb_mulLin, pb_evalSn]
  | cons p rest ih =>
    have h1 : pb_evalSn (E₂.map fun p₂ => (p.1 * p₂.1, p.2 ++ p₂.2)) σ =
        (p.1 * pb_snMono p.2 σ) * pb_evalSn E₂ σ := by
      clear ih
      induction E₂ with
      | nil => simp [pb_evalSn]
      | cons q rest2 ih2 =>
        simp only [List.map_cons, pb_evalSn, List.sum_cons, pb_snMono_append] at ih2 ⊢
        linarith
    have hstep : pb_evalSn (pb_mulLin (p :: rest) E₂) σ =
        pb_evalSn (E₂.map fun p₂ => (p.1 * p₂.1, p.2 ++ p₂.2)) σ + pb_evalSn (pb_mulLin rest E₂) σ := by
      simp only [pb_mulLin, List.flatMap_cons, pb_evalSn_append]
    rw [hstep, h1, ih]
    simp only [pb_evalSn, List.map_cons, List.sum_cons]
    ring

lemma pb_snP_nonneg {n : ℕ} (d : ℕ) (σ : Equiv.Perm (Fin n)) : 0 ≤ pb_snP d σ := by
  unfold pb_snP
  exact Finset.sum_nonneg fun x _ => by positivity

lemma pb_snP_le_one {n : ℕ} (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin n)) :
    pb_snP d σ ≤ 1 := by
  unfold pb_snP
  have hle : ∀ x : Fin n, ((Function.minimalPeriod σ x : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ) ≤ 1 / (n : ℝ) := by
    intro x
    have hper_le : Function.minimalPeriod σ x ≤ n := by
      rw [← pb_orbit_card]
      exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    have hdiv_le : (Function.minimalPeriod σ x : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact_mod_cast hper_le
    gcongr
    exact pow_le_one₀ (by positivity) hdiv_le
  calc ∑ x : Fin n, ((Function.minimalPeriod σ x : ℝ) / (n : ℝ)) ^ (d - 1) / (n : ℝ)
      ≤ ∑ _x : Fin n, (1 / (n : ℝ)) := Finset.sum_le_sum fun x _ => hle x
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn0]

lemma pb_snMono_nonneg {n : ℕ} (l : List ℕ) (σ : Equiv.Perm (Fin n)) : 0 ≤ pb_snMono l σ :=
  Finset.prod_nonneg fun s _ => pb_snP_nonneg _ σ

lemma pb_snMono_le_one {n : ℕ} (hn : 0 < n) (l : List ℕ) (σ : Equiv.Perm (Fin n)) :
    pb_snMono l σ ≤ 1 :=
  Finset.prod_le_one₀ (fun s _ => pb_snP_nonneg _ σ) (fun s _ => pb_snP_le_one hn (by omega) σ)

lemma pb_evalY_abs_le (E : pb_Lin) {x : YSeq} (hx : pb_isSimplex x) :
    |pb_evalY E x| ≤ pb_linNorm E := by
  induction E with
  | nil => simp [pb_evalY, pb_linNorm]
  | cons p rest ih =>
    simp only [pb_evalY, pb_linNorm, List.map_cons, List.sum_cons] at ih ⊢
    calc |p.1 * pb_mono p.2 x + (rest.map fun p => p.1 * pb_mono p.2 x).sum|
        ≤ |p.1 * pb_mono p.2 x| + |(rest.map fun p => p.1 * pb_mono p.2 x).sum| := abs_add_le _ _
      _ ≤ |p.1| * 1 + (rest.map fun p => |p.1|).sum := by
          rw [abs_mul, abs_of_nonneg (pb_mono_nonneg hx p.2)]
          gcongr
          exact pb_mono_le_one hx p.2
      _ = |p.1| + (rest.map fun p => |p.1|).sum := by ring

lemma pb_evalSn_abs_le {n : ℕ} (hn : 0 < n) (E : pb_Lin) (σ : Equiv.Perm (Fin n)) :
    |pb_evalSn E σ| ≤ pb_linNorm E := by
  induction E with
  | nil => simp [pb_evalSn, pb_linNorm]
  | cons p rest ih =>
    simp only [pb_evalSn, pb_linNorm, List.map_cons, List.sum_cons] at ih ⊢
    calc |p.1 * pb_snMono p.2 σ + (rest.map fun p => p.1 * pb_snMono p.2 σ).sum|
        ≤ |p.1 * pb_snMono p.2 σ| + |(rest.map fun p => p.1 * pb_snMono p.2 σ).sum| := abs_add_le _ _
      _ ≤ |p.1| * 1 + (rest.map fun p => |p.1|).sum := by
          rw [abs_mul, abs_of_nonneg (pb_snMono_nonneg p.2 σ)]
          gcongr
          exact pb_snMono_le_one hn p.2 σ
      _ = |p.1| + (rest.map fun p => |p.1|).sum := by ring

def pb_binomTerms (d : ℕ) : List (ℝ × ℕ × ℕ) :=
  (List.range (d - 1)).map fun r => ((Nat.choose d (r + 1) : ℝ), r + 1, d - (r + 1))

lemma pb_list_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma pb_finset_sum_toList {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

lemma pb_finset_prod_toList {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

lemma pb_intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    have hint_s : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
      clear ih hc
      induction s using Finset.induction_on with
      | empty => simpa using intervalIntegrable_const
      | insert d s' hd ih' =>
        simp only [Finset.sum_insert hd]
        exact (hf d (Finset.mem_insert_of_mem (Finset.mem_insert_self d s'))).add
          (ih' fun i hi => hf i (by
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi')))
    rw [intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) hint_s,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma pb_binomTerms_eval {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) :
    ((pb_binomTerms d).map fun p => p.1 * a ^ p.2.1 * b ^ p.2.2).sum =
      (a + b) ^ d - a ^ d - b ^ d := by
  unfold pb_binomTerms
  rw [List.map_map, pb_list_range_sum]
  dsimp only [Function.comp_apply]
  have hadd := add_pow a b d
  by_cases hd1 : d = 1
  · subst hd1; simp
  · have hd2 : 2 ≤ d := by omega
    have h1 : ∑ r ∈ Finset.range (d + 1), a ^ r * b ^ (d - r) * (Nat.choose d r : ℝ) =
        b ^ d + a ^ d + ∑ r ∈ Finset.range (d - 1),
          (Nat.choose d (r + 1) : ℝ) * a ^ (r + 1) * b ^ (d - (r + 1)) := by
      rw [Finset.sum_range_succ, show Finset.range d = Finset.range (d - 1 + 1) by congr 1; omega,
        Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_self, mul_one, Nat.choose_self]
      have hmid : ∑ k ∈ Finset.range (d - 1),
          a ^ (k + 1) * b ^ (d - (k + 1)) * (Nat.choose d (k + 1) : ℝ) =
          ∑ r ∈ Finset.range (d - 1),
            (Nat.choose d (r + 1) : ℝ) * a ^ (r + 1) * b ^ (d - (r + 1)) :=
        Finset.sum_congr rfl fun k _ => by ring
      linarith [hmid]
    linarith [hadd, h1]

def pb_mergePoly : List ℕ → List (ℝ × ℕ × ℕ)
  | [] => [(1, 0, 0)]
  | e :: rest =>
    (pb_binomTerms (e + 1)).flatMap fun p₁ =>
      (pb_mergePoly rest).map fun p₂ => (p₁.1 * p₂.1, p₁.2.1 + p₂.2.1, p₁.2.2 + p₂.2.2)

lemma pb_mergePoly_eval (l : List ℕ) (a b : ℝ) :
    ((pb_mergePoly l).map fun p => p.1 * a ^ p.2.1 * b ^ p.2.2).sum =
      (l.map fun e => (a + b) ^ (e + 1) - a ^ (e + 1) - b ^ (e + 1)).prod := by
  induction l with
  | nil => simp [pb_mergePoly]
  | cons e rest ih =>
    simp only [pb_mergePoly, List.map_cons, List.prod_cons, ← ih]
    rw [← pb_binomTerms_eval (d := e + 1) (by omega) a b]
    generalize pb_binomTerms (e + 1) = L₁
    generalize pb_mergePoly rest = L₂
    induction L₁ with
    | nil => simp
    | cons p₁ r₁ ih₁ =>
      have hinner : ((L₂.map fun p₂ => (p₁.1 * p₂.1, p₁.2.1 + p₂.2.1, p₁.2.2 + p₂.2.2)).map
          fun p => p.1 * a ^ p.2.1 * b ^ p.2.2).sum =
          (p₁.1 * a ^ p₁.2.1 * b ^ p₁.2.2) * (L₂.map fun p => p.1 * a ^ p.2.1 * b ^ p.2.2).sum := by
        clear ih₁
        induction L₂ with
        | nil => simp
        | cons p₂ r₂ ih₂ =>
          simp only [List.map_cons, List.sum_cons, pow_add] at ih₂ ⊢
          linarith
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [hinner, ih₁]
      ring

lemma pb_mono_of_map_finset (l : List ℕ) (T : Finset (Fin l.length)) (x : YSeq) :
    pb_mono (T.toList.map fun s => l[s]) x = ∏ s ∈ T, pb_psum (l[s] + 1) x := by
  have hprod : ∀ (L : List (Fin l.length)),
      pb_mono (L.map fun s => l[s]) x = (L.map fun s => pb_psum (l[s] + 1) x).prod := by
    intro L
    induction L with
    | nil => simp [pb_mono_nil]
    | cons s rest ih => rw [List.map_cons, List.map_cons, pb_mono_cons, List.prod_cons, ih]
  rw [hprod, pb_finset_prod_toList]

lemma pb_snMono_of_map_finset {n : ℕ} (l : List ℕ) (T : Finset (Fin l.length))
    (σ : Equiv.Perm (Fin n)) :
    pb_snMono (T.toList.map fun s => l[s]) σ = ∏ s ∈ T, pb_snP (l[s] + 1) σ := by
  have hprod : ∀ (L : List (Fin l.length)),
      pb_snMono (L.map fun s => l[s]) σ = (L.map fun s => pb_snP (l[s] + 1) σ).prod := by
    intro L
    induction L with
    | nil => simp [pb_snMono_nil]
    | cons s rest ih => rw [List.map_cons, List.map_cons, pb_snMono_cons, List.prod_cons, ih]
  rw [hprod, pb_finset_prod_toList]

def pb_stepMono (l : List ℕ) : pb_Lin :=
  (Finset.univ : Finset (Finset (Fin l.length))).toList.flatMap fun S =>
    let l_in : List ℕ := S.toList.map fun s => l[s]
    let l_out : List ℕ := (Finset.univ \ S).toList.map fun s => l[s]
    let c_split : ℝ := ∫ t : ℝ in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + ((1 : ℝ) - t) ^ (l[s] + 1) - 1)
    let sum_in : ℕ := ∑ s ∈ S, (l[s] + 1)
    let splitPart : pb_Lin := [(c_split, (sum_in + 1) :: l_out)]
    let mergePart : pb_Lin := (pb_mergePoly l_in).flatMap fun p =>
      [(p.1, p.2.1 :: p.2.2 :: l_out), (-p.1, (p.2.1 + p.2.2 + 1) :: l_out)]
    splitPart ++ mergePart

def pb_stepLin (E : pb_Lin) : pb_Lin :=
  E.flatMap fun p => (pb_stepMono p.2).map fun q => (p.1 * q.1, q.2)

lemma pb_evalY_stepMono (l : List ℕ) (x : YSeq) :
    pb_evalY (pb_stepMono l) x =
      ∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            pb_psum ((∑ s ∈ S, (l[s] + 1)) + 2) x +
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * (pb_psum (p.2.1 + 1) x * pb_psum (p.2.2 + 1) x - pb_psum (p.2.1 + p.2.2 + 2) x)).sum) := by
  unfold pb_stepMono
  have hflat : ∀ (L : List (Finset (Fin l.length))) (F : Finset (Fin l.length) → pb_Lin),
      pb_evalY (L.flatMap F) x = (L.map fun S => pb_evalY (F S) x).sum := by
    intro L F
    induction L with
    | nil => simp [pb_evalY]
    | cons S rest ih => simp [pb_evalY_append, ih]
  rw [hflat, pb_finset_sum_toList]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [pb_evalY_append]
  have hsplit : pb_evalY [(∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1),
      ((∑ s ∈ S, (l[s] + 1)) + 1) :: (Finset.univ \ S).toList.map fun s => l[s])] x =
      (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
        ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
          pb_psum ((∑ s ∈ S, (l[s] + 1)) + 2) x) := by
    simp only [pb_evalY, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pb_mono_cons, pb_mono_of_map_finset]
    ring
  have hmerge : pb_evalY ((pb_mergePoly (S.toList.map fun s => l[s])).flatMap fun p =>
      [(p.1, p.2.1 :: p.2.2 :: (Finset.univ \ S).toList.map fun s => l[s]),
       (-p.1, (p.2.1 + p.2.2 + 1) :: (Finset.univ \ S).toList.map fun s => l[s])]) x =
      (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
        ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
          p.1 * (pb_psum (p.2.1 + 1) x * pb_psum (p.2.2 + 1) x - pb_psum (p.2.1 + p.2.2 + 2) x)).sum := by
    generalize pb_mergePoly (S.toList.map fun s => l[s]) = M
    induction M with
    | nil => simp [pb_evalY]
    | cons p rest ih =>
      simp only [List.flatMap_cons, pb_evalY_append, ih, List.map_cons, List.sum_cons]
      simp only [pb_evalY, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        pb_mono_cons, pb_mono_of_map_finset]
      ring
  rw [hsplit, hmerge]
  ring

lemma pb_evalSn_stepMono {n : ℕ} (l : List ℕ) (σ : Equiv.Perm (Fin n)) :
    pb_evalSn (pb_stepMono l) σ =
      ∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            pb_snP ((∑ s ∈ S, (l[s] + 1)) + 2) σ +
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * (pb_snP (p.2.1 + 1) σ * pb_snP (p.2.2 + 1) σ - pb_snP (p.2.1 + p.2.2 + 2) σ)).sum) := by
  unfold pb_stepMono
  have hflat : ∀ (L : List (Finset (Fin l.length))) (F : Finset (Fin l.length) → pb_Lin),
      pb_evalSn (L.flatMap F) σ = (L.map fun S => pb_evalSn (F S) σ).sum := by
    intro L F
    induction L with
    | nil => simp [pb_evalSn]
    | cons S rest ih => simp [pb_evalSn_append, ih]
  rw [hflat, pb_finset_sum_toList]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [pb_evalSn_append]
  have hsplit : pb_evalSn [(∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1),
      ((∑ s ∈ S, (l[s] + 1)) + 1) :: (Finset.univ \ S).toList.map fun s => l[s])] σ =
      (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
        ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
          pb_snP ((∑ s ∈ S, (l[s] + 1)) + 2) σ) := by
    simp only [pb_evalSn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pb_snMono_cons, pb_snMono_of_map_finset]
    ring
  have hmerge : pb_evalSn ((pb_mergePoly (S.toList.map fun s => l[s])).flatMap fun p =>
      [(p.1, p.2.1 :: p.2.2 :: (Finset.univ \ S).toList.map fun s => l[s]),
       (-p.1, (p.2.1 + p.2.2 + 1) :: (Finset.univ \ S).toList.map fun s => l[s])]) σ =
      (∏ s ∈ Finset.univ \ S, pb_snP (l[s] + 1) σ) *
        ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
          p.1 * (pb_snP (p.2.1 + 1) σ * pb_snP (p.2.2 + 1) σ - pb_snP (p.2.1 + p.2.2 + 2) σ)).sum := by
    generalize pb_mergePoly (S.toList.map fun s => l[s]) = M
    induction M with
    | nil => simp [pb_evalSn]
    | cons p rest ih =>
      simp only [List.flatMap_cons, pb_evalSn_append, ih, List.map_cons, List.sum_cons]
      simp only [pb_evalSn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        pb_snMono_cons, pb_snMono_of_map_finset]
      ring
  rw [hsplit, hmerge]
  ring

lemma pb_splitMergeK_mono (l : List ℕ) {x : YSeq} (hx : pb_isSimplex x) :
    splitMergeK (pb_mono l) x = pb_evalY (pb_stepMono l) x := by
  rw [pb_evalY_stepMono]
  unfold splitMergeK
  -- Evaluate the split integral for each i
  have hsplit_val : ∀ i : ℕ,
      (∫ t in (0 : ℝ)..1, pb_mono l (sortSeq (pb_splitSeq x i t))) =
        ∑ S : Finset (Fin l.length),
          (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
            (∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            (x i) ^ (∑ s ∈ S, (l[s] + 1)) := by
    intro i
    have hcongr : ∫ t in (0 : ℝ)..1, pb_mono l (sortSeq (pb_splitSeq x i t)) =
        ∫ t in (0 : ℝ)..1, ∑ S : Finset (Fin l.length),
          (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
            (∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            (x i) ^ (∑ s ∈ S, (l[s] + 1)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [pb_mono_sortSeq (pb_splitSeq_isSimplex hx i ht)]
      unfold pb_mono
      have hterm : ∀ s : Fin l.length,
          pb_psum (l[s] + 1) (pb_splitSeq x i t) =
            (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1) * (x i) ^ (l[s] + 1) +
            pb_psum (l[s] + 1) x := fun s => by
        rw [pb_psum_splitSeq hx i t (by omega)]; ring
      simp_rw [hterm]
      rw [Finset.prod_add, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [hcongr, pb_intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun S _ => ?_
      have hpull : ∀ t : ℝ,
          (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
            (∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            (x i) ^ (∑ s ∈ S, (l[s] + 1)) =
          ((∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) * (x i) ^ (∑ s ∈ S, (l[s] + 1))) *
            (∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) := fun t => by ring
      simp_rw [hpull, intervalIntegral.integral_const_mul]
      ring
    · intro S _
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
  -- Evaluate the merge term for i ≠ j
  have hmerge_val : ∀ {i j : ℕ}, i ≠ j →
      pb_mono l (sortSeq (pb_mergeSeq x i j)) =
        ∑ S : Finset (Fin l.length),
          (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
            ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
              p.1 * (x i) ^ p.2.1 * (x j) ^ p.2.2).sum := by
    intro i j hij
    rw [pb_mono_sortSeq (pb_mergeSeq_isSimplex hx hij)]
    unfold pb_mono
    have hterm : ∀ s : Fin l.length,
        pb_psum (l[s] + 1) (pb_mergeSeq x i j) =
          ((x i + x j) ^ (l[s] + 1) - (x i) ^ (l[s] + 1) - (x j) ^ (l[s] + 1)) +
          pb_psum (l[s] + 1) x := fun s => by
      rw [pb_psum_mergeSeq hx hij (by omega)]; ring
    simp_rw [hterm]
    rw [Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [pb_mergePoly_eval]
    have hprod_S : ((S.toList.map fun s => l[s]).map fun e =>
        (x i + x j) ^ (e + 1) - (x i) ^ (e + 1) - (x j) ^ (e + 1)).prod =
        ∏ s ∈ S, ((x i + x j) ^ (l[s] + 1) - (x i) ^ (l[s] + 1) - (x j) ^ (l[s] + 1)) := by
      rw [List.map_map, pb_finset_prod_toList]
      rfl
    rw [hprod_S, mul_comm]
  -- Now sum over i and j!
  have hinner_eq : ∀ i : ℕ,
      (∑' j : ℕ, x i * x j * (if i = j then
        ∫ t in (0 : ℝ)..1, pb_mono l (sortSeq (pb_splitSeq x i t))
        else pb_mono l (sortSeq (pb_mergeSeq x i j)))) =
      ∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            (x i) ^ ((∑ s ∈ S, (l[s] + 1)) + 2) +
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * ((x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x - (x i) ^ (p.2.1 + p.2.2 + 2))).sum) := by
    intro i
    have hterm_j : ∀ j : ℕ,
        x i * x j * (if i = j then
          ∫ t in (0 : ℝ)..1, pb_mono l (sortSeq (pb_splitSeq x i t))
          else pb_mono l (sortSeq (pb_mergeSeq x i j))) =
        ∑ S : Finset (Fin l.length),
          (if i = j then
            (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
              (∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
              (x i) ^ ((∑ s ∈ S, (l[s] + 1)) + 2)
          else
            (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
              ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
                p.1 * (x i) ^ (p.2.1 + 1) * (x j) ^ (p.2.2 + 1)).sum) := by
      intro j
      split_ifs with hij
      · subst hij
        rw [hsplit_val i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [pow_add]; ring
      · rw [hmerge_val hij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hmul_list : ∀ (M : List (ℝ × ℕ × ℕ)),
            x i * x j * (M.map fun p => p.1 * (x i) ^ p.2.1 * (x j) ^ p.2.2).sum =
            (M.map fun p => p.1 * (x i) ^ (p.2.1 + 1) * (x j) ^ (p.2.2 + 1)).sum := by
          intro M
          induction M with
          | nil => simp
          | cons p rest ih =>
            simp only [List.map_cons, List.sum_cons, mul_add, ih, pow_succ]
            ring
        rw [← mul_assoc, mul_comm (x i * x j), mul_assoc, hmul_list]
    simp_rw [hterm_j]
    -- Show each S-summand is summable in j with exact tsum
    have hS_hasSum : ∀ S : Finset (Fin l.length),
        HasSum (fun j : ℕ =>
          if i = j then
            (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
              (∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
              (x i) ^ ((∑ s ∈ S, (l[s] + 1)) + 2)
          else
            (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
              ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
                p.1 * (x i) ^ (p.2.1 + 1) * (x j) ^ (p.2.2 + 1)).sum)
        ((∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            (x i) ^ ((∑ s ∈ S, (l[s] + 1)) + 2) +
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * ((x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x - (x i) ^ (p.2.1 + p.2.2 + 2))).sum)) := by
      intro S
      let A : ℝ := (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
        (∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
        (x i) ^ ((∑ s ∈ S, (l[s] + 1)) + 2)
      let B : ℕ → ℝ := fun j => (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
        ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
          p.1 * (x i) ^ (p.2.1 + 1) * (x j) ^ (p.2.2 + 1)).sum
      have hB_hasSum : HasSum B ((∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * (x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x).sum) := by
        apply HasSum.mul_left
        generalize pb_mergePoly (S.toList.map fun s => l[s]) = M
        induction M with
        | nil => simpa using hasSum_zero
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : HasSum (fun j : ℕ => p.1 * (x i) ^ (p.2.1 + 1) * (x j) ^ (p.2.2 + 1))
              (p.1 * (x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x) :=
            (pb_isSimplex_pow_summable hx (by omega : 1 ≤ p.2.2 + 1)).hasSum.mul_left _
          exact h1.add ih
      have hdiff_j : ∀ j : ℕ, (if i = j then A else B j) = B j + if j = i then A - B i else 0 := by
        intro j
        by_cases h : j = i
        · subst h; simp
        · have h' : i ≠ j := Ne.symm h
          simp [h, h']
      have htot := hB_hasSum.add (hasSum_ite_eq i (A - B i))
      have htot2 := htot.congr_fun fun j => hdiff_j j
      convert htot2 using 1
      have hBi : ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
          p.1 * (x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x).sum -
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * (x i) ^ (p.2.1 + 1) * (x i) ^ (p.2.2 + 1)).sum =
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * ((x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x - (x i) ^ (p.2.1 + p.2.2 + 2))).sum := by
        generalize pb_mergePoly (S.toList.map fun s => l[s]) = M
        induction M with
        | nil => simp
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons] at ih ⊢
          have hpow : (x i) ^ (p.2.1 + 1) * (x i) ^ (p.2.2 + 1) = (x i) ^ (p.2.1 + p.2.2 + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [mul_assoc p.1 ((x i) ^ (p.2.1 + 1)) ((x i) ^ (p.2.2 + 1)), hpow]
          linarith
      rw [← hBi]
      dsimp only [A, B]
      ring
    exact (hasSum_sum fun S _ => hS_hasSum S).tsum_eq
  have hinner_eq' : ∀ i : ℕ,
      (∑' j : ℕ, x i * x j * (if i = j then
        ∫ t in (0 : ℝ)..1, pb_mono l (sortSeq (fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)))
        else pb_mono l (sortSeq (fun k => if k = i then x i + x j else if k = j then 0 else x k)))) =
      ∑ S : Finset (Fin l.length),
        (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            (x i) ^ ((∑ s ∈ S, (l[s] + 1)) + 2) +
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * ((x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x - (x i) ^ (p.2.1 + p.2.2 + 2))).sum) :=
    hinner_eq
  simp_rw [hinner_eq']
  have houter_hasSum : ∀ S : Finset (Fin l.length),
      HasSum (fun i : ℕ =>
        (∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
          ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
            (x i) ^ ((∑ s ∈ S, (l[s] + 1)) + 2) +
          ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
            p.1 * ((x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x - (x i) ^ (p.2.1 + p.2.2 + 2))).sum))
      ((∏ s ∈ Finset.univ \ S, pb_psum (l[s] + 1) x) *
        ((∫ t in (0 : ℝ)..1, ∏ s ∈ S, (t ^ (l[s] + 1) + (1 - t) ^ (l[s] + 1) - 1)) *
          pb_psum ((∑ s ∈ S, (l[s] + 1)) + 2) x +
        ((pb_mergePoly (S.toList.map fun s => l[s])).map fun p =>
          p.1 * (pb_psum (p.2.1 + 1) x * pb_psum (p.2.2 + 1) x - pb_psum (p.2.1 + p.2.2 + 2) x)).sum)) := by
    intro S
    apply HasSum.mul_left
    apply HasSum.add
    · exact (pb_isSimplex_pow_summable hx (by omega)).hasSum.mul_left _
    · generalize pb_mergePoly (S.toList.map fun s => l[s]) = M
      induction M with
      | nil => simpa using hasSum_zero
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : HasSum (fun i : ℕ => (x i) ^ (p.2.1 + 1) * pb_psum (p.2.2 + 1) x)
            (pb_psum (p.2.1 + 1) x * pb_psum (p.2.2 + 1) x) :=
          (pb_isSimplex_pow_summable hx (by omega : 1 ≤ p.2.1 + 1)).hasSum.mul_right _
        have h2 : HasSum (fun i : ℕ => (x i) ^ (p.2.1 + p.2.2 + 2))
            (pb_psum (p.2.1 + p.2.2 + 2) x) :=
          (pb_isSimplex_pow_summable hx (by omega : 1 ≤ p.2.1 + p.2.2 + 2)).hasSum
        exact ((h1.sub h2).mul_left p.1).add ih
  exact (hasSum_sum fun S _ => houter_hasSum S).tsum_eq

lemma pb_splitMergeK_congr_simplex {f₁ f₂ : YSeq → ℝ}
    (h : ∀ x, pb_isSimplex x → f₁ x = f₂ x) {x : YSeq} (hx : pb_isSimplex x) :
    splitMergeK f₁ x = splitMergeK f₂ x := by
  unfold splitMergeK
  refine tsum_congr fun i => tsum_congr fun j => ?_
  congr 1
  split_ifs with hij
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact h _ (pb_sortSeq_isSimplex (pb_splitSeq_isSimplex hx i ht))
  · exact h _ (pb_sortSeq_isSimplex (pb_mergeSeq_isSimplex hx hij))

end
end TothAddCorrProof
