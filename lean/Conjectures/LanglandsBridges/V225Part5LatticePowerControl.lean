import Mathlib

theorem Conjectures.LanglandsBridges.V225Part5LatticePowerControl : (by
  classical
  exact
    ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      (R : Subring K) [IsLocalRing R] (p : ℕ) [Fact p.Prime]
      (L : Submodule R V) (A : V ≃ₗ[K] V),
      ¬ IsUnit (p : R) → L.FG → Submodule.span K (L : Set V) = ⊤ →
      (∀ x ∈ L, ∃ y ∈ L, A x - x = (p : K)^2 • y) →
      (∀ x ∈ L, ∃ y ∈ L, A.symm x - x = (p : K)^2 • y) →
      let ev := {c : Kˣ | ∃ v : V, v ≠ 0 ∧ A v = (c : K) • v}
      ∀ c ∈ Subgroup.closure ev,
        IsIntegral R (((c : K) - 1) / (p : K)^2) ∧
        ∀ n : ℕ, 0 < n →
          (∃ z : K, IsIntegral R z ∧ (c : K)^n - 1 =
            (n : K) * ((c : K) - 1) * (1 + (p : K) * z)) ∧
          (c ^ n = 1 → c = 1)) := by
  classical
  intro K V _ _ _ _ R _ p hpf L A hpu hL hspan h1 h2 ev
  have hp : p.Prime := hpf.out
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpI : IsIntegral R (p : K) := by
    have h : IsIntegral R (algebraMap R K (p : R)) := isIntegral_algebraMap
    rwa [map_natCast] at h
  have natI : ∀ n : ℕ, IsIntegral R (n : K) := fun n => by
    have h : IsIntegral R (algebraMap R K (n : R)) := isIntegral_algebraMap
    rwa [map_natCast] at h
  have hfin : Module.Finite R L := Module.Finite.iff_fg.mpr hL
  have eig : ∀ (A' : V →ₗ[K] V), (∀ x ∈ L, ∃ y ∈ L, A' x - x = (p : K)^2 • y) → ∀ (c : K) (v : V), v ≠ 0 → A' v = c • v →
      IsIntegral R ((c - 1) / (p : K)^2) := by
    intro A' hA c v hv hc
    let T : V →ₗ[K] V := ((p : K)^2)⁻¹ • (A' - LinearMap.id)
    have hT : ∀ x, T x = ((p : K)^2)⁻¹ • (A' x - x) := fun _ => rfl
    have hTL : ∀ x ∈ L, T x ∈ L := by
      intro x hx
      obtain ⟨y, hy, h⟩ := hA x hx
      rw [hT, h, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hpK), one_smul]; exact hy
    let TL : L →ₗ[R] L := (T.restrictScalars R).restrict hTL
    obtain ⟨q, hq, hq0⟩ := LinearMap.exists_monic_and_aeval_eq_zero R TL
    have hpow : ∀ (n : ℕ) (x : L), ((TL ^ n) x : V) = (T ^ n) x.val := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [pow_succ, pow_succ]
        change ((TL ^ n) (TL x) : V) = (T ^ n) (T x.val)
        rw [ih]; rfl
    let S : V →ₗ[K] V := ∑ n ∈ q.support, (algebraMap R K (q.coeff n)) • T ^ n
    have hSL : ∀ x ∈ (L : Set V), S x = (0 : V →ₗ[K] V) x := by
      intro x hx
      have h := congrArg (fun f : Module.End R L => ((f ⟨x, hx⟩ : L) : V)) hq0
      simp only [Polynomial.aeval_endomorphism, Polynomial.sum] at h
      change L.subtype (∑ n ∈ q.support, q.coeff n • (TL ^ n) ⟨x, hx⟩) = 0 at h
      rw [map_sum] at h
      change (∑ n ∈ q.support, (algebraMap R K (q.coeff n)) • T ^ n) x = 0
      rw [LinearMap.sum_apply, ← h]
      refine Finset.sum_congr rfl fun n _ => ?_
      change (algebraMap R K (q.coeff n)) • (T ^ n) x = q.coeff n • ((TL ^ n) ⟨x, hx⟩ : V)
      rw [hpow, algebraMap_smul]
    have hS0 : S = 0 := LinearMap.ext_on hspan hSL
    have hTv : T v = ((c - 1) / (p : K)^2) • v := by
      rw [hT, hc, div_eq_inv_mul, mul_smul, sub_smul, one_smul]
    have hTn : ∀ n : ℕ, (T ^ n) v = ((c - 1) / (p : K)^2) ^ n • v := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, one_smul]; rfl
      | succ n ih =>
        rw [pow_succ, pow_succ']
        change (T ^ n) (T v) = _
        rw [hTv, map_smul, ih, smul_smul]
    refine ⟨q, hq, ?_⟩
    have h3 : (Polynomial.eval₂ (algebraMap R K) ((c - 1) / (p : K)^2) q) • v = 0 := by
      have h4 : S v = 0 := by rw [hS0]; rfl
      change (∑ n ∈ q.support, (algebraMap R K (q.coeff n)) • T ^ n) v = 0 at h4
      rw [LinearMap.sum_apply] at h4
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.sum_smul, ← h4]
      refine Finset.sum_congr rfl fun n _ => ?_
      change _ = (algebraMap R K (q.coeff n)) • (T ^ n) v
      rw [hTn, smul_smul]
    exact (smul_eq_zero.mp h3).resolve_right hv
  have good : ∀ c ∈ Subgroup.closure ev, IsIntegral R (((c : K) - 1) / (p : K)^2) ∧ IsIntegral R ((((c⁻¹ : Kˣ) : K) - 1) / (p : K)^2) := by
    intro c hc
    induction hc using Subgroup.closure_induction with
    | mem c hc =>
      obtain ⟨v, hv, hAv⟩ := hc
      refine ⟨eig A.toLinearMap h1 c v hv hAv, eig A.symm.toLinearMap h2 _ v hv ?_⟩
      change A.symm v = _
      rw [LinearEquiv.symm_apply_eq, map_smul, hAv, smul_smul, Units.inv_mul, one_smul]
    | one =>
      have h0 : IsIntegral R (0 : K) := isIntegral_zero
      constructor
      · rw [Units.val_one, sub_self, zero_div]; exact h0
      · rw [inv_one, Units.val_one, sub_self, zero_div]; exact h0
    | mul c d _ _ hc hd =>
      have hm : ∀ a b : K, IsIntegral R ((a - 1) / (p : K)^2) → IsIntegral R ((b - 1) / (p : K)^2) →
          IsIntegral R ((a * b - 1) / (p : K)^2) := by
        intro a b ha hb
        have e : (a * b - 1) / (p : K)^2 = (a - 1) / (p : K)^2 + (b - 1) / (p : K)^2 +
            (p : K)^2 * ((a - 1) / (p : K)^2) * ((b - 1) / (p : K)^2) := by
          field_simp; ring
        rw [e]
        exact (ha.add hb).add (((hpI.pow 2).mul ha).mul hb)
      refine ⟨by rw [Units.val_mul]; exact hm _ _ hc.1 hd.1, ?_⟩
      rw [mul_inv, Units.val_mul]; exact hm _ _ hc.2 hd.2
    | inv c _ hc => exact ⟨hc.2, by rw [inv_inv]; exact hc.1⟩
  -- division by small integers
  have hr : ∀ k : ℕ, ∃ r : R, algebraMap R K r * ((k : K) + 2) = (p : K)^(2*k+1) := by
    intro k
    obtain ⟨e, m, hm, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show k + 2 ≠ 0 by omega) p hp.ne_one
    have hmu : IsUnit (m : R) := by
      by_contra hn
      have hc : IsCoprime (p : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
      obtain ⟨a, b, hab⟩ := hc
      have h3 : (a : R) * (p : R) + (b : R) * (m : R) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hab
      have h4 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        rw [← h3]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hpu))
          (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hn))
      exact (IsLocalRing.mem_maximalIdeal _).mp h4 isUnit_one
    obtain ⟨w, hw⟩ := hmu.exists_right_inv
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero p))
    have he : e < k + 2 := by
      have h5 : e < p ^ e := Nat.lt_pow_self hp.one_lt
      have h6 : p ^ e ≤ p ^ e * m := Nat.le_mul_of_pos_right _ hm0
      omega
    refine ⟨(p : R)^(2*k+1-e) * w, ?_⟩
    have h7 : (k : K) + 2 = (p : K)^e * (m : K) := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hk
    have h8 : (m : K) * algebraMap R K w = 1 := by
      have := congrArg (algebraMap R K) hw
      rwa [map_mul, map_natCast, map_one] at this
    have h9 : (p : K)^(2*k+1) = (p : K)^(2*k+1-e) * (p : K)^e := by rw [← pow_add]; congr 1; omega
    rw [h7, map_mul, map_pow, map_natCast, h9]
    linear_combination ((p : K)^(2*k+1-e) * (p : K)^e) * h8
  choose r hr using hr
  have hbin : ∀ (N : ℕ) (a : K), IsIntegral R a → ∃ z : K, IsIntegral R z ∧
      ((p : K)^2 * a + 1)^(N+1) - 1 = ((N+1 : ℕ) : K) * ((p : K)^2 * a) * (1 + (p : K) * z) := by
    intro N a ha
    refine ⟨∑ k ∈ Finset.range N, (N.choose (k+1) : K) * algebraMap R K (r k) * a^(k+1),
      IsIntegral.sum _ fun k _ => ((natI _).mul isIntegral_algebraMap).mul (ha.pow _), ?_⟩
    rw [add_pow, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum, mul_add, Finset.mul_sum]
    have ht : ∀ k ∈ Finset.range N, ((p : K)^2 * a)^(k+1+1) * 1^(N+1-(k+1+1)) * ((N+1).choose (k+1+1) : K) =
        ((N+1 : ℕ) : K) * ((p : K)^2 * a) * ((p : K) * ((N.choose (k+1) : K) * algebraMap R K (r k) * a^(k+1))) := by
      intro k _
      have hk0 : (k : K) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
      have hch : ((N+1 : ℕ) : K) * (N.choose (k+1) : K) = ((N+1).choose (k+1+1) : K) * ((k : K) + 2) := by
        have := congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq N (k+1))
        push_cast at this ⊢
        linear_combination this
      apply mul_right_cancel₀ hk0
      rw [one_pow, mul_one, mul_assoc, ← hch]
      have h3 := hr k
      have h4 : ((p : K)^2 * a)^(k+1+1) = ((p : K)^2 * a) * (p : K) * (p : K)^(2*k+1) * a^(k+1) := by ring
      rw [h4, ← h3]; ring
    rw [Finset.sum_congr rfl ht]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one, zero_add, Nat.choose_one_right, pow_one]
    ring
  have nounit : ∀ z : K, IsIntegral R z → 1 + (p : K) * z ≠ 0 := by
    intro z hz h0
    obtain ⟨q, hq, hq0⟩ := hz
    have hz0 : z ≠ 0 := by rintro rfl; rw [mul_zero] at h0; exact one_ne_zero (by linear_combination h0)
    have hzi : z⁻¹ = algebraMap R K (-(p : R)) := by
      rw [map_neg, map_natCast]
      apply inv_eq_of_mul_eq_one_right
      linear_combination -h0
    letI := invertibleOfNonzero hz0
    have h3 := (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap R K) z q).mpr hq0
    rw [invOf_eq_inv, hzi, Polynomial.eval₂_at_apply] at h3
    have h4 : Polynomial.eval (-(p : R)) q.reverse = 0 := Subtype.ext h3
    have h5 := Polynomial.sub_dvd_eval_sub (-(p : R)) 0 q.reverse
    rw [h4, sub_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse, hq.leadingCoeff, zero_sub] at h5
    obtain ⟨y, hy⟩ := h5
    exact hpu (IsUnit.of_mul_eq_one y (by linear_combination hy))
  intro c hc
  have hci := (good c hc).1
  refine ⟨hci, fun n hn => ?_⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨z, hz, hz2⟩ := hbin N _ hci
  have e1 : (p : K)^2 * (((c : K) - 1) / (p : K)^2) = (c : K) - 1 := mul_div_cancel₀ _ (pow_ne_zero 2 hpK)
  rw [e1, sub_add_cancel] at hz2
  refine ⟨⟨z, hz, hz2⟩, fun h => ?_⟩
  have h3 : (c : K)^(N+1) = 1 := by
    have := congrArg (Units.val) h
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at this
  rw [h3, sub_self] at hz2
  have h4 := (mul_eq_zero.mp hz2.symm).resolve_right (nounit z hz)
  have h5 := (mul_eq_zero.mp h4).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
  exact Units.ext (sub_eq_zero.mp h5)
