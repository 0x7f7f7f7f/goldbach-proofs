import Mathlib

theorem Conjectures.LanglandsBridges.DanusPunctureCycleInverse : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [CharZero k] [Fintype I]
      [AddCommGroup V] [Module k V] (σ : Equiv.Perm I)
      (A : I → Module.End k V) (q : ℕ), 1 < q →
      let U := fun (x : I → V) i => A i (x (σ i))
      let F := fun (x : I → V) i => (q : k) • U x i
      (∀ i, ∃ n : ℕ, 0 < n ∧ ∀ x, (U^[n] x) i = x i) →
      Function.Bijective (fun x => x - F x) ∧
        ∃ m : ℕ, 0 < m ∧ ∀ x, F^[m] x = (q^m : k) • x) := by
  classical
  intro k I V _ _ _ _ _ σ A q hq
  dsimp only
  set U : (I → V) → (I → V) := fun x i => A i (x (σ i))
  set F : (I → V) → (I → V) := fun x i => (q : k) • U x i
  intro hper
  let UL : Module.End k (I → V) :=
    { toFun := U
      map_add' := fun x y => by funext i; exact (A i).map_add (x (σ i)) (y (σ i))
      map_smul' := fun c x => by funext i; exact (A i).map_smul c (x (σ i)) }
  let FL : Module.End k (I → V) := (q : k) • UL
  have hFL_eq : ∀ x : I → V, FL x = F x := fun _ => rfl
  have hU_iter : ∀ (r : ℕ) (x : I → V), U^[r] x = (UL ^ r) x := by
    intro r
    induction r with
    | zero => intro x; rfl
    | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply', pow_succ']
      exact congrArg U (ih x)
  have hF_iter : ∀ (r : ℕ) (x : I → V), F^[r] x = (q ^ r : k) • U^[r] x := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x]
      funext i
      change (q : k) • U ((q ^ r : k) • U^[r] x) i = (q ^ (r + 1) : k) • (U (U^[r] x)) i
      have hlin : U ((q ^ r : k) • U^[r] x) = (q ^ r : k) • U (U^[r] x) := UL.map_smul (q ^ r : k) (U^[r] x)
      rw [hlin]
      simp only [Pi.smul_apply, smul_smul, pow_succ']
  have hFL_pow : ∀ (r : ℕ) (x : I → V), (FL ^ r) x = F^[r] x := by
    intro r
    induction r with
    | zero => intro x; rfl
    | succ r ih =>
      intro x
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg F (ih x)
  let n : I → ℕ := fun i => (hper i).choose
  have hn_pos : ∀ i : I, 0 < n i := fun i => (hper i).choose_spec.1
  have hn_fix : ∀ i : I, ∀ x : I → V, (U^[n i] x) i = x i := fun i => (hper i).choose_spec.2
  have hmul_fix : ∀ (i : I) (t : ℕ) (x : I → V), (U^[t * n i] x) i = x i := by
    intro i t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      have hadd : (t + 1) * n i = n i + t * n i := by ring
      rw [hadd, Function.iterate_add_apply, hn_fix i, ih x]
  let m : ℕ := ∏ i : I, n i
  have hm_pos : 0 < m := Finset.prod_pos fun i _ => hn_pos i
  have hUm : ∀ x : I → V, U^[m] x = x := by
    intro x
    funext i
    have hdvd : n i ∣ m := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, mul_comm]
    exact hmul_fix i t x
  have hFm : ∀ x : I → V, F^[m] x = (q ^ m : k) • x := by
    intro x
    rw [hF_iter m x, hUm x]
  have hFLm : FL ^ m = (q ^ m : k) • (1 : Module.End k (I → V)) := by
    apply LinearMap.ext
    intro x
    rw [hFL_pow m x, hFm x]
    rfl
  have h1_sub_ne : (1 : k) - (q ^ m : k) ≠ 0 := by
    have hqm : 1 < q ^ m := one_lt_pow₀ hq (Nat.pos_iff_ne_zero.mp hm_pos)
    have hcast : ((1 : ℕ) : k) ≠ ((q ^ m : ℕ) : k) := by
      exact_mod_cast (ne_of_lt hqm)
    simpa [sub_eq_zero] using hcast
  let S : Module.End k (I → V) := ∑ r ∈ Finset.range m, FL ^ r
  have hgeom_left : (1 - FL) * S = (1 - (q ^ m : k)) • (1 : Module.End k (I → V)) := by
    dsimp only [S]
    have h1 : (1 - FL) * ∑ r ∈ Finset.range m, FL ^ r =
        (∑ r ∈ Finset.range m, FL ^ r) - ∑ r ∈ Finset.range m, FL ^ (r + 1) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => (pow_succ' FL r).symm
    have htele : (∑ r ∈ Finset.range m, FL ^ r) - ∑ r ∈ Finset.range m, FL ^ (r + 1) =
        1 - FL ^ m := by
      have h := Finset.sum_range_sub' (fun r => FL ^ r) m
      simpa [pow_zero] using h
    rw [h1, htele, hFLm]
    apply LinearMap.ext; intro x; simp [sub_smul]
  have hgeom_right : S * (1 - FL) = (1 - (q ^ m : k)) • (1 : Module.End k (I → V)) := by
    dsimp only [S]
    have h1 : (∑ r ∈ Finset.range m, FL ^ r) * (1 - FL) =
        (∑ r ∈ Finset.range m, FL ^ r) - ∑ r ∈ Finset.range m, FL ^ (r + 1) := by
      rw [mul_sub, mul_one, Finset.sum_mul]
      simp only [pow_succ]
    have htele : (∑ r ∈ Finset.range m, FL ^ r) - ∑ r ∈ Finset.range m, FL ^ (r + 1) =
        1 - FL ^ m := by
      have h := Finset.sum_range_sub' (fun r => FL ^ r) m
      simpa [pow_zero] using h
    rw [h1, htele, hFLm]
    apply LinearMap.ext; intro x; simp [sub_smul]
  let G : Module.End k (I → V) := ((1 : k) - (q ^ m : k))⁻¹ • S
  have hleft : G * (1 - FL) = 1 := by
    dsimp only [G]
    rw [smul_mul_assoc, hgeom_right, smul_smul, inv_mul_cancel₀ h1_sub_ne, one_smul]
  have hright : (1 - FL) * G = 1 := by
    dsimp only [G]
    rw [mul_smul_comm, hgeom_left, smul_smul, inv_mul_cancel₀ h1_sub_ne, one_smul]
  have hbij : Function.Bijective (fun x : I → V => x - F x) := by
    have hfun : (fun x : I → V => x - F x) = (⇑(1 - FL : Module.End k (I → V))) := rfl
    rw [hfun]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 := congrArg G hxy
      have hx : G ((1 - FL) x) = x := congrArg (fun f : Module.End k (I → V) => f x) hleft
      have hy : G ((1 - FL) y) = y := congrArg (fun f : Module.End k (I → V) => f y) hleft
      exact hx.symm.trans (h1.trans hy)
    · intro y
      refine ⟨G y, ?_⟩
      exact congrArg (fun f : Module.End k (I → V) => f y) hright
  exact ⟨hbij, m, hm_pos, hFm⟩
