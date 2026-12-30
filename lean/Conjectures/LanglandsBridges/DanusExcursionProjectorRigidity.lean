import Mathlib

theorem Conjectures.LanglandsBridges.DanusExcursionProjectorRigidity : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [AddCommGroup V] [Module k V]
      (A : I → Module.End k V) (c : I → k) (S : Finset I) (a : I → k)
      (n : I → ℕ) (P : Module.End k V),
      (∀ i j, Function.Commute (A i) (A j)) →
      (∀ i ∈ S, 0 < n i) →
      (∑ i ∈ S, a i * c i) = 1 →
      P = ∑ i ∈ S, a i • A i → P * P = P →
      ∀ x : V, (∀ i ∈ S, ((A i - c i • (1 : Module.End k V)) ^ n i) x = 0) →
        ((P - 1) ^ (1 + ∑ i ∈ S, (n i - 1))) x = 0 ∧ P x = x) := by
  classical
  intro k I V _ _ _ A c S a n P hcomm hpos hsum hP hPidem x hx
  let N : I → Module.End k V := fun i => a i • (A i - c i • (1 : Module.End k V))
  have hAcomm : ∀ i j, Commute (A i) (A j) := fun i j => by
    apply LinearMap.ext
    intro v
    exact hcomm i j v
  have hNcomm : ∀ i j, Commute (N i) (N j) := by
    intro i j
    have h1 : Commute (A i - c i • (1 : Module.End k V)) (A j - c j • (1 : Module.End k V)) :=
      ((hAcomm i j).sub_right (Commute.smul_right (Commute.one_right _) _)).sub_left
        (Commute.smul_left (Commute.one_left _) _)
    exact (h1.smul_left (a i)).smul_right (a j)
  have hNx : ∀ i ∈ S, ((N i) ^ n i) x = 0 := by
    intro i hi
    dsimp only [N]
    rw [smul_pow, LinearMap.smul_apply, hx i hi, smul_zero]
  have hpow_zero : ∀ (f : Module.End k V) {m r : ℕ}, m ≤ r → (f ^ m) x = 0 → (f ^ r) x = 0 := by
    intro f m r hmr hfm
    have hr : r = (r - m) + m := by omega
    rw [hr, pow_add, Module.End.mul_apply, hfm, map_zero]
  have hpair : ∀ (f g : Module.End k V) (m₁ m₂ : ℕ), Commute f g →
      (f ^ (m₁ + 1)) x = 0 → (g ^ (m₂ + 1)) x = 0 →
      ((f + g) ^ (1 + m₁ + m₂)) x = 0 := by
    intro f g m₁ m₂ hfg hf hg
    have hadd : 1 + m₁ + m₂ = m₁ + m₂ + 1 := by omega
    rw [hadd, hfg.add_pow, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro r _
    have hnat : ∀ (h : Module.End k V) (d : ℕ), (h * (d : Module.End k V)) x = d • h x := by
      intro h d
      rw [Module.End.mul_apply]
      have hd : (d : Module.End k V) x = d • x := by simp
      rw [hd, map_nsmul]
    rw [hnat]
    by_cases h : m₁ + 1 ≤ r
    · have hfg' : (f ^ r * g ^ (m₁ + m₂ + 1 - r)) x =
          (g ^ (m₁ + m₂ + 1 - r) * f ^ r) x := by
        rw [((hfg.pow_left r).pow_right _).eq]
      rw [hfg', Module.End.mul_apply, hpow_zero f h hf, map_zero, smul_zero]
    · have h' : m₂ + 1 ≤ m₁ + m₂ + 1 - r := by omega
      rw [Module.End.mul_apply, hpow_zero g h' hg, map_zero, smul_zero]
  have hsum_nilp : ∀ T : Finset I,
      (∀ i ∈ T, 0 < n i) → (∀ i ∈ T, ((N i) ^ n i) x = 0) →
      ((∑ i ∈ T, N i) ^ (1 + ∑ i ∈ T, (n i - 1))) x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert i T hi ih =>
      intro hposT hNT
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hi_pos : 0 < n i := hposT i (Finset.mem_insert_self i T)
      have hni : (n i - 1) + 1 = n i := by omega
      have h1 : (N i ^ ((n i - 1) + 1)) x = 0 := by
        rw [hni]
        exact hNT i (Finset.mem_insert_self i T)
      have h2 : ((∑ j ∈ T, N j) ^ ((∑ j ∈ T, (n j - 1)) + 1)) x = 0 := by
        have := ih (fun j hj => hposT j (Finset.mem_insert_of_mem hj))
                   (fun j hj => hNT j (Finset.mem_insert_of_mem hj))
        rwa [Nat.add_comm] at this
      have hc : Commute (N i) (∑ j ∈ T, N j) :=
        Commute.sum_right T N (N i) (fun j _ => hNcomm i j)
      have hidx : 1 + ((n i - 1) + ∑ j ∈ T, (n j - 1)) =
          1 + (n i - 1) + ∑ j ∈ T, (n j - 1) := by omega
      rw [hidx]
      exact hpair (N i) (∑ j ∈ T, N j) (n i - 1) (∑ j ∈ T, (n j - 1)) hc h1 h2
  have hPsub : P - 1 = ∑ i ∈ S, N i := by
    dsimp only [N]
    simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, hsum, one_smul, hP]
  let M : ℕ := 1 + ∑ i ∈ S, (n i - 1)
  have hM : ((P - 1) ^ M) x = 0 := by
    rw [hPsub]
    exact hsum_nilp S hpos hNx
  refine ⟨hM, ?_⟩
  have hQidem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P - P + P := by rw [hPidem]
    _ = 1 - P := by noncomm_ring
  have hQpow : ∀ m : ℕ, 1 ≤ m → (1 - P) ^ m = 1 - P := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m => rw [pow_succ, ih (by omega), hQidem]
  have hpow_neg : (P - 1) ^ M = (-1 : Module.End k V) ^ M * (1 - P) := by
    have : P - 1 = (-1 : Module.End k V) * (1 - P) := by noncomm_ring
    rw [this, (Commute.neg_one_left (1 - P)).mul_pow, hQpow M (by omega)]
  have hneg_sq : (-1 : Module.End k V) ^ M * (-1 : Module.End k V) ^ M = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1P : (1 - P) x = 0 := by
    have h0 : ((-1 : Module.End k V) ^ M) (((-1 : Module.End k V) ^ M * (1 - P)) x) = 0 := by
      rw [← hpow_neg, hM, map_zero]
    rw [← Module.End.mul_apply, ← mul_assoc, hneg_sq, one_mul] at h0
    exact h0
  rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1P
  exact h1P.symm
