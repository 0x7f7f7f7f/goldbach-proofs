import Mathlib

theorem Conjectures.Liuxiv.EulerSingleDeletionMultisets : (∀ (K V : Type) [Field K] [DecidableEq K] (S : Finset V) (d : V → ℕ)
    (N : ℕ) (A B : V → Multiset K) (L : PowerSeries K),
  PowerSeries.constantCoeff L = 1 →
  (∀ v ∈ S, 0 < d v ∧ (A v).card ≤ N ∧ (B v).card ≤ N) →
  let P := fun s : Multiset K =>
    (s.map fun a => 1 - Polynomial.C a * (Polynomial.X : Polynomial K)).prod
  let D := fun (v : V) (s : Multiset K) =>
    L * (Polynomial.expand K (d v) (P s) : PowerSeries K)
  let nz := fun s : Multiset K => s.filter (fun a => a ≠ 0)
  ((∀ v ∈ S, D v (A v) = D v (B v)) ↔
    ∀ v ∈ S, nz (A v) = nz (B v)) ∧
  ((∀ v ∈ S, ∀ j : ℕ, j ≤ N →
    PowerSeries.coeff (d v * j) (D v (A v)) = PowerSeries.coeff (d v * j) (D v (B v))) ↔
    ∀ v ∈ S, nz (A v) = nz (B v))) := by
  classical
  intro K V _ _ S d N A B L hl hs P D nz
  have pc (x : K) (s : Multiset K) :
      P (x ::ₘ s) = (1 - Polynomial.C x * Polynomial.X) * P s := by simp [P]
  have pn (s : Multiset K) : P (nz s) = P s := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons x s ih =>
      by_cases h : x = 0
      · subst x
        simpa [nz, pc] using ih
      · simp [nz, h, pc, show P (s.filter fun a => a ≠ 0) = P s from ih]
  have root (x : K) (hx : x ≠ 0) (s : Multiset K) :
      (P s).eval x⁻¹ = 0 ↔ x ∈ s := by
    simp only [P, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero_iff, Multiset.mem_map, Function.comp_apply,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero]
    constructor
    · rintro ⟨a, ha, he⟩
      have e : a = x := (mul_inv_eq_one₀ hx).mp he.symm
      exact e ▸ ha
    · exact fun h => ⟨x, h, (mul_inv_cancel₀ hx).symm⟩
  have inj : ∀ s t : Multiset K, P s = P t → nz s = nz t := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro t he
      symm
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      obtain ⟨hm, hn⟩ := Multiset.mem_filter.mp hx
      have hz := (root x hn t).mpr hm
      rw [← he] at hz
      simp [P] at hz
    | cons x s ih =>
      intro t he
      by_cases hx : x = 0
      · subst x
        have h : P s = P t := by simpa [pc] using he
        simpa [nz] using ih t h
      have hxt : x ∈ t := (root x hx t).mp (by
        rw [← he]; exact (root x hx _).mpr (Multiset.mem_cons_self _ _))
      obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hxt
      have hne : (1 - Polynomial.C x * Polynomial.X : Polynomial K) ≠ 0 := by
        intro h
        have hh := congrArg (Polynomial.eval (0 : K)) h
        simp at hh
      rw [pc, pc] at he
      have eq := ih u (mul_left_cancel₀ hne he)
      simpa [nz, hx] using congrArg (fun m => x ::ₘ m) eq
  have deg (s : Multiset K) : (P s).natDegree ≤ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp [P]
    | cons x s ih =>
      rw [pc, Multiset.card_cons]
      apply Polynomial.natDegree_mul_le.trans
      have h : (1 - Polynomial.C x * Polynomial.X : Polynomial K).natDegree ≤ 1 := by
        apply (Polynomial.natDegree_sub_le _ _).trans
        exact max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
      omega
  have fwd : (∀ v ∈ S, nz (A v) = nz (B v)) → ∀ v ∈ S, D v (A v) = D v (B v) := by
    intro h v hv
    have eq : P (A v) = P (B v) := by rw [← pn (A v), h v hv, pn]
    simp [D, eq]
  have back : (∀ v ∈ S, ∀ j : ℕ, j ≤ N →
      PowerSeries.coeff (d v * j) (D v (A v)) = PowerSeries.coeff (d v * j) (D v (B v))) →
      ∀ v ∈ S, nz (A v) = nz (B v) := by
    intro h v hv
    obtain ⟨hd, ha, hb⟩ := hs v hv
    apply inj
    by_contra hn
    let T := P (A v) - P (B v)
    let Q : PowerSeries K := Polynomial.expand K (d v) T
    have hQ : Q ≠ 0 := by
      simp only [Q, Ne, Polynomial.coe_eq_zero_iff]
      intro he
      exact sub_ne_zero.mpr hn ((Polynomial.expand_injective hd) (he.trans (map_zero _).symm))
    have hc := PowerSeries.coeff_order hQ
    change PowerSeries.coeff Q.order.toNat (Polynomial.expand K (d v) T : PowerSeries K) ≠ 0 at hc
    rw [Polynomial.coeff_coe, Polynomial.coeff_expand hd] at hc
    split_ifs at hc with hdv
    · have hj : Q.order.toNat / d v ≤ N := (Polynomial.le_natDegree_of_ne_zero hc).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le ((deg _).trans ha) ((deg _).trans hb)))
      have hz : PowerSeries.order L = 0 := by
        by_contra hne
        exact one_ne_zero (hl.symm.trans (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hne))
      have hnL : L ≠ 0 := by intro h'; simp [h'] at hl
      have ho := PowerSeries.coeff_order (mul_ne_zero hnL hQ)
      rw [PowerSeries.order_mul, hz, zero_add] at ho
      have he := h v hv _ hj
      rw [Nat.mul_div_cancel' hdv] at he
      apply ho
      change PowerSeries.coeff _ (L * (Polynomial.expand K (d v) (P (A v) - P (B v)) : PowerSeries K)) = 0
      rw [map_sub, Polynomial.coe_sub, mul_sub, map_sub, sub_eq_zero]
      exact he
    · exact hc rfl
  exact ⟨⟨fun h => back (fun v hv j _ => by rw [h v hv]), fwd⟩,
    ⟨back, fun h v hv j _ => by rw [fwd h v hv]⟩⟩
