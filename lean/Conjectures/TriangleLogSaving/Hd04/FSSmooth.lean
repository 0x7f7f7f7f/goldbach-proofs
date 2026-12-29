import Conjectures.TriangleLogSaving.Hd04.FSConvolution

/-!
We majorize a harmonic sum by a truncated sieve sum times the product of
the local factors for omitted primes. On introducing a prime p, division by p
sends its multiples into a shorter interval with the same allowed primes.
-/

namespace HD04.FourSieve.Lower

open Finset

/- Harmonic mass supported on a finite set of exceptional primes. -/
def smooth (U : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun i => i.primeFactors ⊆ Q

noncomputable def loss (p : ℕ) : ℝ := (p : ℝ) / (p - 1 : ℝ)

lemma one_le_loss {p : ℕ} (h : 2 ≤ p) : 1 ≤ loss p := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
  unfold loss
  exact (one_le_div (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)

lemma quotient_mem {p i U : ℕ} (hi : i ∈ Icc 1 U) (hp : 0 < p) (hd : p ∣ i) :
    i / p ∈ Icc 1 U := by
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi₁ hd) hp, (Nat.div_le_self i p).trans hi₂⟩

lemma cancel_weight {p i j : ℕ} (hp : 0 < p) (h : p * j = i) :
    (p : ℝ) * (i : ℝ)⁻¹ = (j : ℝ)⁻¹ := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [← h, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp', one_mul]

lemma smooth_strip (U V : ℕ) (Q : Finset ℕ) {p : ℕ} (hp₀ : 0 < p) (hV : U / p ≤ V) :
    (p : ℝ) * (∑ i ∈ (smooth U (insert p Q)).filter (fun i => p ∣ i), (i : ℝ)⁻¹) ≤
      ∑ i ∈ smooth V (insert p Q), (i : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun i => i / p) ?_ ?_ ?_ ?_
  · intro i hi j hj he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (fun k => p * k) he).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hs,hd⟩ := mem_filter.mp hj
    obtain ⟨hj',hf⟩ := mem_filter.mp hs
    have hj₀ : j ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hj').1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (quotient_mem hj' hp₀ hd)).1,
      (Nat.div_le_div_right (mem_Icc.mp hj').2).trans hV⟩,
      (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hj₀).trans hf⟩
  · intro i hi
    exact (cancel_weight hp₀ (Nat.mul_div_cancel' (mem_filter.mp hi).2)).le
  · intro i _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg i)

lemma smooth_keep (U : ℕ) (Q : Finset ℕ) (p : ℕ) :
    (∑ i ∈ (smooth U (insert p Q)).filter (fun i => ¬ p ∣ i), (i : ℝ)⁻¹) ≤
      ∑ i ∈ smooth U Q, (i : ℝ)⁻¹ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hs,hd⟩ := mem_filter.mp hi
    obtain ⟨hi',hf⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hi', ?_⟩
    intro q hq
    rcases mem_insert.mp (hf hq) with rfl | hmem
    · exact (hd (Nat.dvd_of_mem_primeFactors hq)).elim
    · exact hmem
  · intro i _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg i)

lemma smooth_step (U : ℕ) (Q : Finset ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ smooth U (insert p Q), (i : ℝ)⁻¹) ≤
      loss p * ∑ i ∈ smooth U Q, (i : ℝ)⁻¹ := by
  let S := smooth U (insert p Q)
  let A := S.filter (fun i => p ∣ i)
  let C := S.filter (fun i => ¬ p ∣ i)
  let w := fun i : ℕ => (i : ℝ)⁻¹
  have hp₀ : 0 < p := by omega
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ha : (p : ℝ) * ∑ i ∈ A, w i ≤ ∑ i ∈ S, w i :=
    smooth_strip U U Q hp₀ (Nat.div_le_self _ _)
  have hc : (∑ i ∈ C, w i) ≤ ∑ i ∈ smooth U Q, w i := smooth_keep U Q p
  have hsum : (∑ i ∈ A, w i) + ∑ i ∈ C, w i = ∑ i ∈ S, w i :=
    Finset.sum_filter_add_sum_filter_not S (fun i => p ∣ i) w
  change (∑ i ∈ S, w i) ≤ ((p : ℝ) / (p - 1 : ℝ)) * ∑ i ∈ smooth U Q, w i
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr
  have hs : (∑ i ∈ S, w i) ≤ (∑ i ∈ A, w i) + ∑ i ∈ smooth U Q, w i :=
    hsum.ge.trans (add_le_add_right hc _)
  linarith only [ha, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) p)]

lemma smooth_bound (U : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (∑ i ∈ smooth U Q, (i : ℝ)⁻¹) ≤ ∏ p ∈ Q, loss p := by
  induction Q using Finset.induction_on with
  | empty =>
    have hsub : smooth U ∅ ⊆ {1} := by
      intro i hi
      obtain ⟨hi',hf⟩ := mem_filter.mp hi
      have h := Nat.primeFactors_eq_empty.mp (Finset.subset_empty.mp hf)
      exact mem_singleton.mpr (h.resolve_left (Nat.ne_of_gt (mem_Icc.mp hi').1))
    calc
      _ ≤ ∑ i ∈ ({1} : Finset ℕ), (i : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by simp
  | @insert p Q hmem ih =>
    have hp := hQ p (mem_insert_self _ _)
    rw [Finset.prod_insert hmem]
    exact (smooth_step U Q hp).trans (mul_le_mul_of_nonneg_left
      (ih (fun q hq => hQ q (mem_insert_of_mem hq))) (zero_le_one.trans (one_le_loss hp)))

lemma smooth_insert (U : ℕ) (Q : Finset ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ smooth U (insert p Q), (i : ℝ)⁻¹) ≤
      (∑ i ∈ smooth U Q, (i : ℝ)⁻¹) + w 1 p * ∑ i ∈ smooth (U / p) Q, (i : ℝ)⁻¹ := by
  have hp₀ : 0 < p := by omega
  have hpp : (0 : ℝ) < p := by positivity
  have hstrip := (smooth_strip U (U / p) Q hp₀ le_rfl).trans (smooth_step (U / p) Q hp)
  have hl : loss p = (p : ℝ) * w 1 p := by
    unfold loss w
    rw [← mul_div_assoc, mul_one]
  rw [hl, mul_assoc] at hstrip
  rw [← sum_filter_add_sum_filter_not _ (fun i => p ∣ i), add_comm]
  exact add_le_add (smooth_keep U Q p) ((mul_le_mul_iff_right₀ hpp).mp hstrip)

lemma smooth_H (U : ℕ) (P Q : Finset ℕ) (hP : ∀ p ∈ P, 9 ≤ p)
    (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (∑ i ∈ smooth U (P ∪ Q), (i : ℝ)⁻¹) ≤ H 1 P U * ∏ p ∈ Q, loss p := by
  induction P using Finset.induction_on generalizing U with
  | empty =>
    rw [empty_union]
    by_cases hu : U = 0
    · simp [hu, H, Finset.sum_filter, smooth]
    simpa [H, Finset.sum_filter, Nat.one_le_iff_ne_zero, hu] using smooth_bound U Q hQ
  | @insert p P h ih =>
    have hp := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, 9 ≤ q := fun q hq => hP q (mem_insert_of_mem hq)
    rw [insert_union, H_insert 1 P h (by omega) U, add_mul, mul_assoc (w 1 p)]
    exact (smooth_insert U (P ∪ Q) (p := p) (by omega)).trans
      (add_le_add (ih U hP') (mul_le_mul_of_nonneg_left (ih (U / p) hP')
        (w_nonneg (by norm_num) (by norm_num) hp)))

end HD04.FourSieve.Lower
