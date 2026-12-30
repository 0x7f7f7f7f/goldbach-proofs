import Mathlib

private theorem unitGenerator (K E : Type) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (q n : ℕ) (hq : 2 ≤ q) (hk : Fintype.card K = q^2) (hn : 0 < n) (hd : Module.finrank K E = n) :
    let Q := q ^ n
    ∃ z : Eˣ, orderOf z = Q+1 ∧
      ∀ W : Submodule K E, (∀ x ∈ W, z.val * x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  classical
  intro Q
  have hQ : 1 < Q := one_lt_pow₀ (show 1 < q by omega) hn.ne'
  have hcard : Fintype.card E = Q^2 := by
    rw [Module.card_eq_pow_finrank (K := K),hd,hk,← pow_mul,mul_comm 2,pow_mul]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hv : Q+1 ∣ orderOf g := by
    rw [hg,Nat.card_eq_fintype_card,Fintype.card_units,hcard]
    refine ⟨Q-1,?_⟩
    rw [Nat.mul_sub,Nat.mul_one,add_mul,one_mul,sq]
    omega
  let z := g^(orderOf g / (Q+1))
  have hz : orderOf z = Q+1 := orderOf_pow_orderOf_div (orderOf_pos g).ne' hv
  refine ⟨z,hz,?_⟩
  let F := IntermediateField.adjoin K ({z.val} : Set E)
  have htop : F = ⊤ := by
    apply IntermediateField.finrank_eq_one_iff_eq_top.mp
    have hpos : 0 < Module.finrank F E := Module.finrank_pos
    by_contra hne
    have h2 : 2 ≤ Module.finrank F E := by omega
    have hmul := Module.finrank_mul_finrank K F E
    rw [hd] at hmul
    have hsmall : 2*Module.finrank K F ≤ n := by
      have := Nat.mul_le_mul_left (Module.finrank K F) h2
      omega
    let _ : Fintype F := Fintype.ofFinite _
    let a : F := ⟨z.val,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
    have ha : a ≠ 0 := fun h => z.ne_zero (congrArg (fun x : F => x.val) h)
    have hp : z ^ (Fintype.card F - 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_one]
      exact congrArg (fun x : F => x.val) (FiniteField.pow_card_sub_one_eq_one a ha)
    have hdvd := orderOf_dvd_of_pow_eq_one hp
    rw [hz] at hdvd
    have hle := Nat.le_of_dvd (show 0 < Fintype.card F - 1 from Nat.sub_pos_of_lt Fintype.one_lt_card) hdvd
    have hcf : Fintype.card F ≤ Q := by
      rw [Module.card_eq_pow_finrank (K := K),hk,← pow_mul]
      exact Nat.pow_le_pow_right (show 0 < q by omega) hsmall
    omega
  intro W hW
  by_cases hw : W = ⊥
  · exact .inl hw
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have hmul (a : E) (ha : a ∈ Algebra.adjoin K ({z.val} : Set E)) :
      ∀ y ∈ W, a*y ∈ W := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hW
    | algebraMap r =>
      intro y hy
      rw [← Algebra.smul_def]
      exact W.smul_mem _ hy
    | add a b _ _ h₁ h₂ =>
      intro y hy
      rw [add_mul]
      exact W.add_mem (h₁ y hy) (h₂ y hy)
    | mul a b _ _ h₁ h₂ =>
      intro y hy
      rw [mul_assoc]
      exact h₁ _ (h₂ y hy)
  right
  apply top_unique
  intro y _
  have hmem : y/x ∈ Algebra.adjoin K ({z.val} : Set E) := by
    rw [← IntermediateField.adjoin_toSubalgebra,show IntermediateField.adjoin K ({z.val} : Set E) = ⊤ from htop]
    exact IntermediateField.mem_top
  simpa only [div_mul_cancel₀ _ hx0] using hmul (y/x) hmem x hx


private theorem unitComm {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (Q : ℕ) (z : Eˣ) (hz : orderOf z = Q + 1)
    (hs : ∀ W : Submodule K E, (∀ x ∈ W, z.val * x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hn : ∀ x : E, (∀ y : E, Algebra.trace K E (x * y ^ Q) = 0) → x = 0)
    (T : E ≃ₗ[K] E) :
    ((∀ x, T (z.val * x) = z.val * T x) ∧
      (∀ x y, Algebra.trace K E (T x * (T y) ^ Q) = Algebra.trace K E (x * y ^ Q))) ↔
    ∃ i : ℕ, i < Q + 1 ∧ ∀ x, T x = z.val ^ i * x := by
  have hprim : IsPrimitiveRoot z.val (Q + 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hz)
  constructor
  · rintro ⟨ht, hi⟩
    let W := LinearMap.ker (T.toLinearMap - Algebra.lmul K E (T 1))
    have hw (x : E) : x ∈ W ↔ T x = T 1 * x := by
      change T x - T 1 * x = 0 ↔ _
      exact sub_eq_zero
    have htop : W = ⊤ := by
      refine (hs W ?_).resolve_left ?_
      · intro x hx
        rw [hw, ht, (hw _).mp hx]
        ring
      · intro h
        have ho := (hw 1).mpr (mul_one _).symm
        rw [h, Submodule.mem_bot] at ho
        exact one_ne_zero ho
    have hT (x : E) : T x = T 1 * x := (hw _).mp (htop.symm ▸ Submodule.mem_top)
    have hpow : T 1 ^ (Q+1) = 1 := by
      apply sub_eq_zero.mp
      apply hn
      intro y
      rw [sub_mul, map_sub, sub_eq_zero, ← hi 1 y, hT y, mul_pow, pow_succ]
      congr 1
      ring
    obtain ⟨i, hi', e⟩ := hprim.eq_pow_of_pow_eq_one hpow
    exact ⟨i, hi', fun x => by rw [hT x, e]⟩
  · rintro ⟨i, _, ht⟩
    constructor
    · intro x
      rw [ht, ht x]
      ring
    · intro x y
      rw [ht x, ht y, mul_pow]
      congr 1
      calc
        _ = (z.val ^ (Q+1))^i * (x*y^Q) := by rw [← pow_mul _ (Q+1) i, mul_comm (Q+1), pow_mul _ i (Q+1), pow_succ]; ring
        _ = _ := by rw [hprim.pow_eq_one, one_pow, one_mul]


theorem Conjectures.Liuxiv.UnitaryOddEllipticAction : (∀ (K E : Type) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (q n : ℕ), 2 ≤ q → Fintype.card K = q ^ 2 → Odd n →
    Module.finrank K E = n →
  let Q := q ^ n
  let H := fun x y : E => Algebra.trace K E (x * y ^ Q)
  (∀ (a : K) (x y u : E), H (a • x + y) u = a * H x u + H y u) ∧
  (∀ x y, H y x = H x y ^ q) ∧
  (∀ x, (∀ y, H x y = 0) → x = 0) ∧
  ∃ z : Eˣ, orderOf z = Q + 1 ∧
    (∀ W : Submodule K E, (∀ x ∈ W, z.val * x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ T : E ≃ₗ[K] E,
      ((∀ x, T (z.val * x) = z.val * T x) ∧ (∀ x y, H (T x) (T y) = H x y)) ↔
      ∃ i : ℕ, i < Q + 1 ∧ ∀ x, T x = z.val ^ i * x) := by
  classical
  intro K E _ _ _ _ _ q n hq hk ho hd Q H
  have hcard : Fintype.card E = Q^2 := by
    rw [Module.card_eq_pow_finrank (K := K),hd,hk,← pow_mul,mul_comm 2,pow_mul]
  have hFF (y : E) : (y^Q)^Q = y := by
    rw [← pow_mul,← sq,← hcard,FiniteField.pow_card]
  have hn (x : E) (hx : ∀ y, H x y = 0) : x = 0 := by
    apply (traceForm_nondegenerate K E).1
    intro y
    have h := hx (y^Q)
    unfold H at h
    rw [hFF] at h
    exact h
  have ht (x : E) : Algebra.trace K E (x^Q) = (Algebra.trace K E x)^Q := by
    obtain ⟨p,hp,m,hm,hpow⟩ := FiniteField.card' E
    obtain ⟨a,ha⟩ := Nat.exists_base_eq_prime_pow_of_prime_pow_eq_base_pow hm
      (by decide : (2 : ℕ) ≠ 0) (hpow.symm.trans hcard)
    have : Fact p.Prime := ⟨hm⟩
    apply FaithfulSMul.algebraMap_injective K E
    rw [map_pow (algebraMap K E),FiniteField.algebraMap_trace_eq_sum_pow,
      FiniteField.algebraMap_trace_eq_sum_pow,ha,sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul,← pow_mul,mul_comm]
  refine ⟨?_,?_,hn,?_⟩
  · intro a x y u
    unfold H
    rw [add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]
  · intro x y
    have h := ht (x*y^Q)
    rw [mul_pow,hFF,mul_comm] at h
    have hqk (t : K) : t^Q = t^q := by
      obtain ⟨j,hj⟩ := ho
      unfold Q
      rw [hj,pow_succ,pow_mul, pow_mul q 2 j,← hk,FiniteField.pow_card_pow]
    rw [hqk] at h
    exact h
  · obtain ⟨z,hz,hs⟩ := unitGenerator K E q n hq hk ho.pos hd
    refine ⟨z,hz,hs,?_⟩
    intro T
    exact unitComm Q z hz hs hn T

