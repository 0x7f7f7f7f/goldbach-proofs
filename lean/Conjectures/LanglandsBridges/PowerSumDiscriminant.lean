import Mathlib

namespace PowerSumWitness

open MvPolynomial Finset

variable {n : ℕ}
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

noncomputable def substP (n : ℕ) : Poly n →ₐ[ℚ] Poly n :=
  aeval (fun i : Fin n => psum (Fin n) ℚ (i.val + 1))

def Rep (k : ℕ) (f : Poly n) : Prop :=
  ∃ P : Poly n, IsWeightedHomogeneous (fun i : Fin n => i.val + 1) P k ∧ substP n P = f

variable {k l : ℕ} {f g : Poly n}

lemma Rep.zero : Rep k (0 : Poly n) :=
  ⟨0, isWeightedHomogeneous_zero ℚ _ _, map_zero _⟩

lemma Rep.one : Rep 0 (1 : Poly n) :=
  ⟨1, isWeightedHomogeneous_one ℚ _, map_one _⟩

lemma Rep.neg (h : Rep k f) : Rep k (-f) := by
  obtain ⟨P, hp, rfl⟩ := h
  exact ⟨-P, hp.neg, map_neg _ _⟩

lemma Rep.add (h : Rep k f) (t : Rep k g) : Rep k (f + g) := by
  obtain ⟨P, hp, rfl⟩ := h
  obtain ⟨Q, hq, rfl⟩ := t
  exact ⟨P + Q, hp.add hq, map_add _ _ _⟩

lemma Rep.mul (h : Rep k f) (t : Rep l g) : Rep (k + l) (f * g) := by
  obtain ⟨P, hp, rfl⟩ := h
  obtain ⟨Q, hq, rfl⟩ := t
  exact ⟨P * Q, hp.mul hq, map_mul _ _ _⟩

lemma Rep.scale (h : Rep k f) (a : Rep 0 g) : Rep k (g * f) := by
  simpa only [zero_add] using a.mul h

lemma Rep.sign (m : ℕ) : Rep 0 ((-1 : Poly n) ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact Rep.one
  | succ m ih => rw [pow_succ]; exact ih.mul Rep.one.neg

lemma Rep.sum {ι : Type} (s : Finset ι) (p : ι → Poly n)
    (h : ∀ i ∈ s, Rep k (p i)) : Rep k (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Rep.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Rep.prod {ι : Type} (s : Finset ι) (p : ι → Poly n) (w : ι → ℕ)
    (h : ∀ i ∈ s, Rep (w i) (p i)) : Rep (∑ i ∈ s, w i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; exact Rep.one
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma small (hk : k ≤ n) : Rep k (psum (Fin n) ℚ k) := by
  cases k with
  | zero =>
    unfold psum
    apply Rep.sum
    intro i _
    rw [pow_zero]
    exact Rep.one
  | succ k =>
    exact ⟨X ⟨k, hk⟩, isWeightedHomogeneous_X ℚ _ _, by simp [substP]⟩

lemma elementary (n k : ℕ) : Rep k (esymm (Fin n) ℚ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : n < k
    · have he : powersetCard k (univ : Finset (Fin n)) = ∅ :=
        powersetCard_eq_empty.mpr (by simpa using hk)
      rw [esymm, he, sum_empty]
      exact Rep.zero
    by_cases hz : k = 0
    · rw [hz, esymm_zero]
      exact Rep.one
    have hm : Rep k ((k : Poly n) * esymm (Fin n) ℚ k) := by
      rw [mul_esymm_eq_sum]
      refine Rep.scale ?_ (Rep.sign _)
      apply Rep.sum
      intro a ha
      obtain ⟨hs, ht⟩ := mem_filter.mp ha
      have he : a.1 + a.2 = k := mem_antidiagonal.mp hs
      exact he ▸ ((ih a.1 ht).scale (Rep.sign a.1)).mul (small (n := n) (k := a.2) (by omega))
    have hc : Rep 0 (C (σ := Fin n) (k : ℚ)⁻¹) :=
      ⟨C (k : ℚ)⁻¹, isWeightedHomogeneous_C _ _, by simp [substP, algebraMap_eq]⟩
    have hi : C (σ := Fin n) (k : ℚ)⁻¹ * k = 1 := by
      have hn : (k : ℚ) ≠ 0 := by exact_mod_cast hz
      simpa using congrArg (C (σ := Fin n)) (inv_mul_cancel₀ hn)
    simpa only [← mul_assoc, hi, one_mul] using hm.scale hc

lemma powers (n k : ℕ) : Rep k (psum (Fin n) ℚ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ n
    · exact small hk
    rw [psum_eq_mul_esymm_sub_sum _ _ k (by omega), sub_eq_add_neg]
    have hn : Rep 0 (k : Poly n) :=
      ⟨C (k : ℚ), isWeightedHomogeneous_C _ _, by simp [substP]⟩
    refine Rep.add ((elementary n k).scale ((Rep.sign _).mul hn)) (Rep.neg ?_)
    apply Rep.sum
    intro a ha
    obtain ⟨hs, ht⟩ := mem_filter.mp ha
    have he : a.1 + a.2 = k := mem_antidiagonal.mp hs
    have hp := ht.1
    exact he ▸ ((elementary n a.1).scale (Rep.sign a.1)).mul (ih a.2 (by omega))

open Matrix

lemma discr (n : ℕ) : Rep (n * (n - 1))
    (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : Poly n) ^ 2) := by
  let V := vandermonde (X : Fin n → Poly n)
  have hV : V.transpose * V = Matrix.of (fun i j : Fin n => psum (Fin n) ℚ (i.val + j.val)) := by
    ext i j : 1
    simp [V, Matrix.mul_apply, vandermonde_apply, psum, pow_add]
  simp_rw [Finset.prod_pow]
  rw [← det_vandermonde, sq]
  change Rep _ (V.det * V.det)
  have hd : V.det * V.det = (V.transpose * V).det := by
    rw [det_mul, det_transpose]
  rw [hd, hV, det_apply]
  apply Rep.sum
  intro σ _
  have hw : (∑ i : Fin n, ((σ i).val + i.val)) = n * (n - 1) := by
    rw [sum_add_distrib, Equiv.sum_comp σ (fun i : Fin n => i.val), ← mul_two,
      Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id_mul_two]
  have ht := Rep.prod univ (fun i : Fin n => psum (Fin n) ℚ ((σ i).val + i.val))
    (fun i => (σ i).val + i.val) (fun _ _ => powers _ _)
  rw [hw] at ht
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h, one_smul, Matrix.of_apply] using ht
  · simp only [h, Units.neg_smul, one_smul, Matrix.of_apply]
    exact ht.neg

end PowerSumWitness

theorem Conjectures.LanglandsBridges.PowerSumDiscriminant : (by
  classical
  exact
    ∀ n : ℕ, ∃ P : MvPolynomial (Fin n) ℚ,
      (∀ d ∈ P.support, (∑ i : Fin n, (i.val + 1) * d i) = n * (n - 1)) ∧
      ∀ (R : Type) [CommRing R] [Algebra ℚ R] (z : Fin n → R),
        MvPolynomial.aeval (fun i : Fin n => ∑ j : Fin n, z j ^ (i.val + 1)) P =
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) ^ 2) := by
  classical
  intro n
  obtain ⟨P, hp, he⟩ := PowerSumWitness.discr n
  refine ⟨P, ?_, ?_⟩
  · intro d hd
    have h := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa only [Finsupp.weight_eq_sum, smul_eq_mul, mul_comm] using h
  · intro R _ _ z
    have h := congrArg (MvPolynomial.aeval z) he
    have hc : (MvPolynomial.aeval z).comp (PowerSumWitness.substP n) =
        MvPolynomial.aeval (fun i : Fin n => ∑ j : Fin n, z j ^ (i.val + 1)) := by
      ext i
      simp [PowerSumWitness.substP, MvPolynomial.psum]
    rw [← hc, AlgHom.comp_apply]
    simpa only [map_prod, map_pow, map_sub, MvPolynomial.aeval_X] using h
