import Mathlib

theorem Conjectures.Liuxiv.CuspidalProjector : (∀ (G V I : Type) [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
  (P N : I → Subgroup G) (r : I → ℕ),
  let stable := fun (H : Subgroup G) (W : Submodule ℂ V) =>
    ∀ g ∈ H, ∀ v ∈ W, ρ g v ∈ W
  let fix := fun (H : Subgroup G) (v : V) => ∀ g ∈ H, ρ g v = v
  (∀ W, stable ⊤ W → W = ⊥ ∨ W = ⊤) →
  (∀ i, N i ≤ P i ∧ P i ≤ Subgroup.normalizer (N i : Set G)) →
  (∃ i v, v ≠ 0 ∧ fix (N i) v) →
  ∃ (i : I) (E : Module.End ℂ V),
    let W := LinearMap.range E
    W ≠ ⊥ ∧ E * E = E ∧ (∀ g ∈ P i, Commute E (ρ g)) ∧
    (∀ v ∈ W, fix (N i) v) ∧
    (∀ U ≤ W, stable (P i) U → U = ⊥ ∨ U = W) ∧
    (∀ (H : Subgroup G) (j : I), r j < r i → N j ≤ H ⊔ N i →
      ∀ v ∈ W, fix H v → v = 0) ∧
    Function.Injective (fun v g => E (ρ g v)) ∧
    ∀ v g, ∀ p ∈ P i, E (ρ (p * g) v) = ρ p (E (ρ g v))) := by
  intro G V I _ _ _ _ _ ρ P N r stable fix hirr hNP hex
  classical
  -- 1. Choose i minimizing r i among those with a nonzero N i-fixed vector
  have hex_m : ∃ m : ℕ, ∃ i : I, r i = m ∧ ∃ v : V, v ≠ 0 ∧ fix (N i) v := by
    rcases hex with ⟨i, v, hv_ne, hv_fix⟩
    exact ⟨r i, i, rfl, v, hv_ne, hv_fix⟩
  let m := Nat.find hex_m
  obtain ⟨i, hi_eq, v0, hv0_ne, hv0_fix⟩ := Nat.find_spec hex_m
  have hi_min : ∀ j : I, r j < r i → ∀ v : V, fix (N j) v → v = 0 := by
    intro j hj v hv
    by_contra hne
    exact Nat.find_min hex_m (hi_eq ▸ hj) ⟨j, rfl, v, hne, hv⟩
  -- 2. Fixed-point submodule W_full of N i
  let W_full : Submodule ℂ V := ⨅ g : N i, LinearMap.ker (ρ g.1 - LinearMap.id)
  have hmem_Wfull : ∀ v : V, v ∈ W_full ↔ fix (N i) v := by
    intro v
    simp only [W_full, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero, fix, Subtype.forall]
  have hWfull_ne : W_full ≠ ⊥ := by
    intro hbot
    have : v0 ∈ (⊥ : Submodule ℂ V) := hbot ▸ (hmem_Wfull v0).mpr hv0_fix
    exact hv0_ne ((Submodule.mem_bot ℂ).mp this)
  have hWfull_stab : stable (P i) W_full := by
    intro p hp v hv
    rw [hmem_Wfull] at hv ⊢
    intro n hn
    have hnorm := (hNP i).2 hp
    have hconj : p⁻¹ * n * p ∈ N i := by
      have h1 := Subgroup.mem_normalizer_iff.mp hnorm (p⁻¹ * n * p)
      have : p * (p⁻¹ * n * p) * p⁻¹ = n := by group
      rw [this] at h1
      exact h1.mpr hn
    have hmul : ρ n (ρ p v) = ρ p (ρ (p⁻¹ * n * p) v) := by
      have : n * p = p * (p⁻¹ * n * p) := by group
      change (ρ n * ρ p) v = (ρ p * ρ (p⁻¹ * n * p)) v
      rw [← map_mul, ← map_mul, this]
    rw [hmul, hv _ hconj]
  -- 3. Minimal-dimension nonzero P i-stable submodule W ≤ W_full
  have hex_d : ∃ d : ℕ, ∃ W : Submodule ℂ V,
      W ≤ W_full ∧ stable (P i) W ∧ W ≠ ⊥ ∧ Module.finrank ℂ W = d :=
    ⟨Module.finrank ℂ W_full, W_full, le_rfl, hWfull_stab, hWfull_ne, rfl⟩
  obtain ⟨W, hW_le, hW_stab, hW_ne, hW_dim⟩ := Nat.find_spec hex_d
  have hW_irr : ∀ U ≤ W, stable (P i) U → U = ⊥ ∨ U = W := by
    intro U hUW hU_stab
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · refine Or.inr ?_
      have hle : Module.finrank ℂ W ≤ Module.finrank ℂ U := by
        rw [hW_dim]
        exact Nat.find_min' hex_d ⟨U, hUW.trans hW_le, hU_stab, hU, rfl⟩
      exact Submodule.eq_of_le_of_finrank_le hUW hle
  -- 4. Maschke projection E onto W commuting with P i
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let p0 : Module.End ℂ V := W.subtype.comp (Submodule.linearProjOfIsCompl W C hWC)
  have hp0_mem : ∀ v : V, p0 v ∈ W := fun v => (Submodule.linearProjOfIsCompl W C hWC v).2
  have hp0_id : ∀ w ∈ W, p0 w = w := fun w hw => by
    change ((Submodule.linearProjOfIsCompl W C hWC w : W) : V) = w
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hWC ⟨w, hw⟩)
  let c : ℂ := ((Fintype.card (P i) : ℂ))⁻¹
  let E : Module.End ℂ V := c • ∑ g : P i, (ρ g.1).comp (p0.comp (ρ g.1⁻¹))
  have hcard_ne : (Fintype.card (P i) : ℂ) ≠ 0 := by
    haveI : Nonempty (P i) := ⟨⟨1, (P i).one_mem⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hE_apply : ∀ v : V, E v = c • ∑ g : P i, ρ g.1 (p0 (ρ g.1⁻¹ v)) := by
    intro v
    simp [E, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have hE_mem : ∀ v : V, E v ∈ W := by
    intro v
    rw [hE_apply]
    exact W.smul_mem c (Submodule.sum_mem W fun g _ => hW_stab g.1 g.2 _ (hp0_mem _))
  have hE_id : ∀ w ∈ W, E w = w := by
    intro w hw
    rw [hE_apply]
    have hterm : ∀ g : P i, ρ g.1 (p0 (ρ g.1⁻¹ w)) = w := by
      intro g
      rw [hp0_id _ (hW_stab g.1⁻¹ ((P i).inv_mem g.2) w hw)]
      change (ρ g.1 * ρ g.1⁻¹) w = w
      rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    change (((Fintype.card (P i) : ℂ))⁻¹ * (Fintype.card (P i) : ℂ)) • w = w
    rw [inv_mul_cancel₀ hcard_ne, one_smul]
  have hrange : LinearMap.range E = W := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩; exact hE_mem u
    · intro hv; exact ⟨v, hE_id v hv⟩
  have hE_idem : E * E = E := by
    ext v
    exact hE_id (E v) (hE_mem v)
  have hE_comm : ∀ p ∈ P i, Commute E (ρ p) := by
    intro p hp
    ext v
    change E (ρ p v) = ρ p (E v)
    rw [hE_apply, hE_apply, map_smul, map_sum]
    congr 1
    let e : P i ≃ P i := Equiv.mulLeft ⟨p, hp⟩
    refine (Fintype.sum_equiv e (fun g => ρ p (ρ g.1 (p0 (ρ g.1⁻¹ v))))
      (fun g => ρ g.1 (p0 (ρ g.1⁻¹ (ρ p v)))) ?_).symm
    intro g
    change ρ p (ρ g.1 (p0 (ρ g.1⁻¹ v))) = ρ (p * g.1) (p0 (ρ ((p * g.1)⁻¹) (ρ p v)))
    have h1 : ρ (p * g.1) (p0 (ρ ((p * g.1)⁻¹) (ρ p v))) =
        ρ p (ρ g.1 (p0 (ρ ((p * g.1)⁻¹ * p) v))) := by
      change (ρ (p * g.1)) (p0 ((ρ (p * g.1)⁻¹ * ρ p) v)) =
        (ρ p * ρ g.1) (p0 (ρ ((p * g.1)⁻¹ * p) v))
      rw [← map_mul, ← map_mul]
    rw [h1]
    have hinv : (p * g.1)⁻¹ * p = g.1⁻¹ := by group
    rw [hinv]
  -- 5. Assemble all conclusions
  refine ⟨i, E, ?_, hE_idem, hE_comm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrange]; exact hW_ne
  · intro v hv
    rw [hrange] at hv
    exact (hmem_Wfull v).mp (hW_le hv)
  · intro U hU hU_stab
    rw [hrange] at hU ⊢
    exact hW_irr U hU hU_stab
  · intro H j hj hNj v hv hfixH
    rw [hrange] at hv
    let K : Subgroup G :=
      { carrier := {g : G | ρ g v = v}
        one_mem' := by simp [map_one]
        mul_mem' := fun {a b} ha hb => by
          change (ρ (a * b)) v = v
          rw [map_mul]
          change ρ a (ρ b v) = v
          rw [hb, ha]
        inv_mem' := fun {a} ha => by
          have : ρ a⁻¹ (ρ a v) = ρ a⁻¹ v := by rw [ha]
          have h1 : ρ a⁻¹ (ρ a v) = v := by
            change (ρ a⁻¹ * ρ a) v = v
            rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
          exact this.symm.trans h1 }
    have hHK : H ≤ K := fun g hg => hfixH g hg
    have hNK : N i ≤ K := fun g hg => (hmem_Wfull v).mp (hW_le hv) g hg
    have hNjK : N j ≤ K := hNj.trans (sup_le hHK hNK)
    exact hi_min j hj v (fun g hg => hNjK hg)
  · intro v1 v2 h
    let K : Submodule ℂ V := ⨅ g : G, LinearMap.ker (E.comp (ρ g))
    have hmem_K : ∀ v : V, v ∈ K ↔ ∀ g : G, E (ρ g v) = 0 := by
      intro v
      simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
    have hK_stab : stable ⊤ K := by
      intro x _ v hv
      rw [hmem_K] at hv ⊢
      intro g
      have : ρ g (ρ x v) = ρ (g * x) v := by
        change (ρ g * ρ x) v = ρ (g * x) v
        rw [← map_mul]
      rw [this]
      exact hv (g * x)
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have hne : ∃ w ∈ W, w ≠ 0 := by
        by_contra hall
        apply hW_ne
        ext w
        constructor
        · intro hw
          by_contra h0
          exact hall ⟨w, hw, h0⟩
        · intro hw; rw [(Submodule.mem_bot ℂ).mp hw]; exact W.zero_mem
      rcases hne with ⟨w, hw, hw_ne⟩
      have h0 : E (ρ 1 w) = 0 := (hmem_K w).mp (htop ▸ Submodule.mem_top) 1
      rw [map_one, Module.End.one_apply, hE_id w hw] at h0
      exact hw_ne h0
    have hK_bot : K = ⊥ := (hirr K hK_stab).resolve_right hK_ne_top
    have hdiff : v1 - v2 ∈ K := (hmem_K (v1 - v2)).mpr fun g => by
      have hg := congrFun h g
      dsimp only at hg
      rw [map_sub, map_sub, hg, sub_self]
    exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp (hK_bot ▸ hdiff))
  · intro v g p hp
    have hmul : ρ (p * g) v = ρ p (ρ g v) := by
      rw [map_mul]; rfl
    rw [hmul]
    exact congrArg (fun f : Module.End ℂ V => f (ρ g v)) (hE_comm p hp).eq
