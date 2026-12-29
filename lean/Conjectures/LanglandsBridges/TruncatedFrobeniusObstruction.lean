import Mathlib

section
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
open Module

theorem tfDim (σ : K ≃+* K) (f : V →ₛₗ[σ.toRingHom] U) :
    finrank K V ≤ finrank K U + finrank K (LinearMap.ker f) := by
  let H := LinearMap.ker f
  let g := H.liftQ f le_rfl
  have hg : LinearMap.ker g = ⊥ := H.ker_liftQ_eq_bot f le_rfl le_rfl
  have hinj := LinearMap.ker_eq_bot.mp hg
  let b := Module.finBasis K (V ⧸ H)
  have hi : LinearIndependent K (g.toAddMonoidHom ∘ b) := by
    apply b.linearIndependent.map_of_surjective_injective σ g.toAddMonoidHom σ.surjective
    · intro x hx
      exact hinj (hx.trans (map_zero g).symm)
    · intro a x
      exact g.map_smulₛₗ a x
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  rw [← H.finrank_quotient_add_finrank]
  exact Nat.add_le_add_right hh _

theorem tfStep (σ : K ≃+* K) (f : V →ₛₗ[σ.toRingHom] V) (L P : Submodule K V) (h : L ≤ P) :
    finrank K (P.comap f) + finrank K L ≤ finrank K P + finrank K (L.comap f) := by
  let W := L.comap P.subtype
  let g : (P.comap f) →ₛₗ[σ.toRingHom] P :=
    { toFun := fun v => ⟨f v, v.property⟩
      map_add' := fun x y => Subtype.ext (map_add f (x : V) (y : V))
      map_smul' := fun r x => Subtype.ext (f.map_smulₛₗ r (x : V)) }
  have he := tfDim σ (W.mkQ.comp g)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at he
  have h1 : finrank K (W.comap g) = finrank K (L.comap f) :=
    (Submodule.comapSubtypeEquivOfLe (Submodule.comap_mono (f := f) h)).finrank_eq
  have h2 : finrank K W = finrank K L := (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have h3 := W.finrank_quotient_add_finrank
  omega

theorem tfGrow (σ : K ≃+* K) (f : V →ₛₗ[σ.toRingHom] V) (L : Submodule K V)
    (h : ∀ x ∈ L, f x ∈ L) (a : ℕ) :
    ∃ P : Submodule K V, L ≤ P ∧ (∀ x : V, f^[a] x = 0 → x ∈ P) ∧
      finrank K P ≤ finrank K L + a * (finrank K (L.comap f) - finrank K L) := by
  induction a with
  | zero =>
    refine ⟨L, le_rfl, ?_, by simp⟩
    intro x hx
    change x = 0 at hx
    exact hx.symm ▸ L.zero_mem
  | succ a ih =>
    obtain ⟨P, hP, hker, hdim⟩ := ih
    refine ⟨P.comap f, fun x hx => hP (h x hx), ?_, ?_⟩
    · intro x hx
      exact hker (f x) hx
    · have ht := tfStep σ f L P hP
      rw [Nat.succ_mul]
      omega

end

theorem tfArith {I : Type*} [Fintype I] (c : I → ℕ) (q D : ℕ) (hq : 3 ≤ q)
    (hc : ∀ i, 2 ≤ c i) (h : 2 + (∑ i, c i) ≤ 2 * (D + ∑ i, (c i + q - 1) / q)) (j : I) :
    2 + (q - 2) * c j ≤ 2 * q * D := by
  classical
  let r (i : I) := (c i + q - 1) / q
  have hr (i : I) : r i * q ≤ c i + q - 1 := Nat.div_mul_le_self _ _
  have hr' (i : I) : 2 * r i ≤ c i := by
    have h1 := hr i
    have h2 := hc i
    by_cases hh : r i = 0
    · omega
    have h3 := Nat.mul_le_mul_left (r i - 1) hq
    rw [Nat.sub_mul (r i) 1 q, one_mul] at h3
    omega
  have hsum : 2 * (∑ i ∈ Finset.univ.erase j, r i) ≤ ∑ i ∈ Finset.univ.erase j, c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hr' i
  change 2 + (∑ i, c i) ≤ 2 * (D + ∑ i, r i) at h
  rw [← Finset.add_sum_erase _ c (Finset.mem_univ j),
    ← Finset.add_sum_erase _ r (Finset.mem_univ j)] at h
  have hi : 2 + c j ≤ 2 * (D + r j) := by omega
  have hj := hr j
  have hcj := hc j
  rw [Nat.sub_mul]
  have hj' : r j * q + 1 ≤ c j + q := by omega
  have hfinal : 2 + q * c j ≤ 2 * q * D + 2 * c j := by
    nlinarith only [hj', Nat.mul_le_mul_right q hi]
  have hpos := Nat.mul_le_mul_right (c j) (show 2 ≤ q by omega)
  omega
theorem tfZero {K : Type*} [Field K] (σ : K ≃+* K) {I : Type*} (c : I → ℕ) (p : ℕ)
    (F : ((i : I) → Fin (c i) → K) → ((i : I) → Fin (c i) → K))
    (hF : ∀ x i j, F x i j = ∑ h : Fin (c i), if p * h.val = j.val then σ (x i h) else 0)
    (a : ℕ) (x : (i : I) → Fin (c i) → K)
    (hx : ∀ i (h : Fin (c i)), p ^ a * h.val < c i → x i h = 0) : F^[a] x = 0 := by
  induction a generalizing x with
  | zero =>
    funext i h
    exact hx i h (by simpa using h.isLt)
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    intro i j hj
    rw [hF]
    apply Finset.sum_eq_zero
    intro h _
    split_ifs with he
    · rw [hx i h (by rw [pow_succ, mul_assoc, he]; exact hj), map_zero]
    · rfl

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.TruncatedFrobeniusObstruction : (by
  classical
  exact
    ∀ (K : Type*) [Field K] (σ : K ≃+* K) (I : Type*) [Fintype I] [Nonempty I]
      (c : I → ℕ) (p a : ℕ),
      let M := (i : I) → Fin (c i) → K
      let F : M → M := fun x i j =>
        ∑ h : Fin (c i), if p * h.val = j.val then σ (x i h) else 0
      let e : M := fun _ j => if j.val = 0 then 1 else 0
      let q := p ^ a
      ∀ (L : Submodule K M),
        let δ := Module.finrank K (Submodule.span K {x : M | F x ∈ L}) - Module.finrank K L
        2 ≤ p → 3 ≤ q → (∀ i, 2 ≤ c i) →
        2 * Module.finrank K L = (∑ i, c i) →
        e ∈ L → (∀ x ∈ L, F x ∈ L) →
        (2 + (∑ i, c i) ≤ 2 * (a * δ + ∑ i, (c i + q - 1) / q)) ∧
          (∀ j, 2 + (q - 2) * c j ≤ 2 * q * a * δ)) := by
  classical
  intro K _ σ I _ _ c p a M F e q L δ hp hq hc hdim he hL
  haveI : FiniteDimensional K M := by unfold M; infer_instance
  let f : M →ₛₗ[σ.toRingHom] M :=
    { toFun := F
      map_add' := by
        intro x y
        funext i j
        change (∑ h : Fin (c i), if p * h.val = j.val then σ (x i h + y i h) else 0) =
          (∑ h : Fin (c i), if p * h.val = j.val then σ (x i h) else 0) +
          (∑ h : Fin (c i), if p * h.val = j.val then σ (y i h) else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        split_ifs <;> simp
      map_smul' := by
        intro r x
        funext i j
        change (∑ h : Fin (c i), if p * h.val = j.val then σ (r * x i h) else 0) =
          σ r * (∑ h : Fin (c i), if p * h.val = j.val then σ (x i h) else 0)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        split_ifs <;> simp }
  have hδ : δ = Module.finrank K (L.comap f) - Module.finrank K L := by
    change Module.finrank K (Submodule.span K (L.comap f : Set M)) - _ = _
    rw [Submodule.span_eq]
  obtain ⟨P, hP, hker, hbound⟩ := tfGrow σ f L hL a
  rw [← hδ] at hbound
  let r := fun i => (c i + q - 1) / q
  have hq0 : 0 < q := by omega
  have hrc (i : I) : r i ≤ c i := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hq0).mpr
    have hci := hc i
    have hmul := Nat.mul_le_mul_left (c i) hq
    rw [Nat.succ_mul]
    omega
  let N := (i : I) → Fin (r i) → K
  haveI : FiniteDimensional K N := by unfold N; infer_instance
  let π : M →ₗ[K] N :=
    { toFun := fun x i j => x i ⟨j.val, lt_of_lt_of_le j.isLt (hrc i)⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  have hle : LinearMap.ker π ≤ P := by
    intro x hx
    have h0 := LinearMap.mem_ker.mp hx
    apply hker
    apply tfZero σ c p F (fun _ _ _ => rfl) a x
    intro i h hh
    have hh' : h.val < r i := by
      apply (Nat.le_div_iff_mul_le hq0).mpr
      change q * h.val < c i at hh
      rw [Nat.succ_mul, mul_comm h.val]
      omega
    exact congrFun (congrFun h0 i) ⟨h.val, hh'⟩
  have hlt : LinearMap.ker π < P := by
    refine lt_of_le_not_ge hle ?_
    intro hh
    have h0 := LinearMap.mem_ker.mp (hh (hP he))
    let i := Classical.choice (inferInstance : Nonempty I)
    have hri : 0 < r i := by
      apply Nat.div_pos _ hq0
      have := hc i
      omega
    have hbad := congrFun (congrFun h0 i) ⟨0, hri⟩
    change (if (0 : ℕ) = 0 then (1 : K) else 0) = 0 at hbad
    simp at hbad
  have hlow := Submodule.finrank_lt_finrank_of_lt hlt
  have hrank := π.finrank_range_add_finrank_ker
  have hupper := (LinearMap.range π).finrank_le
  have hN : Module.finrank K N = ∑ i, r i := by
    unfold N
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin]
  have hM : Module.finrank K M = ∑ i, c i := by
    unfold M
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin]
  have hmain : 2 + (∑ i, c i) ≤ 2 * (a * δ + ∑ i, r i) := by omega
  refine ⟨hmain, ?_⟩
  intro j
  rw [mul_assoc (2 * q)]
  exact tfArith c q (a * δ) hq hc hmain j

