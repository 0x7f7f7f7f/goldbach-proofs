import Conjectures.TriangleLogSaving.Hd01.Weights
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree

-- FSLower
section
/-! The logarithmic lower estimate, keeping track of all primes dividing N. -/

open Finset

namespace HD01.FourSieve
namespace Lower

lemma loss_four {p : ℕ} (hp : 2 ≤ p) : (loss p)^4 ≤ 1 + 30 / (p : ℝ) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (0 : ℝ) < p - 1 := by linarith
  have h₂ : (0 : ℝ) < p := by linarith
  have h₃ : (0 : ℝ) ≤ p - 2 := by linarith
  unfold loss
  field_simp
  linarith only [h₃, pow_nonneg h₃ 2, pow_nonneg h₃ 3, pow_nonneg h₃ 4]

lemma loss_small : (∏ p ∈ Icc 2 8, loss p) ≤ 128 := by
  have hcard : (Icc 2 8 : Finset ℕ).card = 7 := by decide
  calc
    _ ≤ ∏ _p ∈ Icc 2 8, (2 : ℝ) := by
      refine prod_le_prod₀ (fun p hp => zero_le_one.trans (one_le_loss (mem_Icc.mp hp).1)) ?_
      intro p hp
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
      exact (div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith)
    _ = 128 := by rw [prod_const, hcard]; norm_num

def bad (N : ℕ) := N.primeFactors ∪ Icc 2 8

lemma bad_ge {N p : ℕ} (hp : p ∈ bad N) : 2 ≤ p := by
  rcases mem_union.mp hp with hn | hs
  · exact (Nat.prime_of_mem_primeFactors hn).two_le
  · exact (mem_Icc.mp hs).1

lemma loss_bad (N : ℕ) : (∏ p ∈ bad N, loss p)^4 ≤ W N * 128^4 := by
  have h₀ : 0 ≤ ∏ p ∈ bad N, loss p :=
    prod_nonneg (fun _ h => zero_le_one.trans (one_le_loss (bad_ge h)))
  have h₁ : 1 ≤ ∏ p ∈ N.primeFactors ∩ Icc 2 8, loss p :=
    one_le_prod₀ fun _ h => one_le_loss (mem_Icc.mp (mem_inter.mp h).2).1
  have h₂ : (∏ p ∈ bad N, loss p) ≤ (∏ p ∈ N.primeFactors, loss p) * 128 := by
    refine (le_mul_of_one_le_right h₀ h₁).trans ?_
    rw [bad, prod_union_inter]
    exact mul_le_mul_of_nonneg_left loss_small
      (prod_nonneg fun _ h => zero_le_one.trans
        (one_le_loss (Nat.prime_of_mem_primeFactors h).two_le))
  refine (pow_le_pow_left₀ h₀ h₂ 4).trans ?_
  rw [mul_pow, ← Finset.prod_pow]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ h => loss_four (Nat.prime_of_mem_primeFactors h).two_le)

lemma primes_large {Y N p : ℕ} (hp : p ∈ primes Y N) : 9 ≤ p :=
  (mem_Icc.mp (mem_filter.mp hp).1).1

lemma log_H (Y N : ℕ) (hY : 2 ≤ Y) (hN : 0 < N) :
    Real.log Y ≤ H 1 (primes Y N) Y * ∏ p ∈ bad N, loss p := by
  have h₁ : (Icc 1 Y) ⊆ smooth Y (primes Y N ∪ bad N) := by
    intro i hi
    refine mem_filter.mpr ⟨hi, fun p hp => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpy := (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hi).2
    by_cases hs : p ≤ 8
    · exact mem_union_right _ (mem_union_right _ (mem_Icc.mpr ⟨hpr.two_le, hs⟩))
    by_cases hd : p ∣ N
    · exact mem_union_right _ (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,hN.ne'⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpy⟩, hpr, hd⟩)
  have h₂ := log_add_one_le_harmonic Y
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h₂
  have h₃ : 0 < Y := by omega
  calc
    _ ≤ Real.log (↑(Y+1) : ℝ) := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.le_succ Y)
    _ ≤ ∑ i ∈ Icc 1 Y, (i : ℝ)⁻¹ := h₂
    _ ≤ ∑ i ∈ smooth Y (primes Y N ∪ bad N), (i : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => by positivity)
    _ ≤ _ := smooth_H Y (primes Y N) (bad N) (fun _ h => primes_large h) (fun _ h => bad_ge h)

end Lower

open Lower in
theorem lower_H (Y N : ℕ) (hY : 2 ≤ Y) (hN : 0 < N) :
    (Real.log Y)^4 ≤ C * W N * H 4 (primes Y N) (Y^4) := by
  have hP : ∀ p ∈ primes Y N, 9 ≤ p := fun _ h => primes_large h
  have hw := zero_le_one.trans (one_le_W N)
  have hh := H_nonneg (c := 4) (by norm_num) le_rfl hP (Y^4)
  have hc : (128 : ℝ)^4 ≤ C := le_add_of_nonneg_left (Real.exp_pos _).le
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  calc
    _ ≤ (H 1 (primes Y N) Y * ∏ p ∈ bad N, loss p)^4 :=
      pow_le_pow_left₀ (Real.log_nonneg hy) (log_H Y N hY hN) 4
    _ ≤ H 4 (primes Y N) (Y^4) * (W N * 128^4) := by
      rw [mul_pow]
      exact mul_le_mul (H_four (primes Y N) hP Y) (loss_bad N) (by positivity) hh
    _ = 128^4 * W N * H 4 (primes Y N) (Y^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) hh

end HD01.FourSieve
end

-- FSAffine
section
open Finset

namespace HD01.FourSieve.Sieve

/-- An invertible affine change of residue permutes a complete period. -/
theorem sum_affine (p a r : ℕ) (hp : 0 < p) (hr : Nat.Coprime p r) (f : ℕ → ℝ) :
    (∑ i ∈ range p, f ((a + r * i) % p)) = ∑ j ∈ range p, f j := by
  let e := fun i : ℕ => (a + r * i) % p
  have hi : Set.InjOn e ↑(range p) := by
    intro i hi j hj he
    have h : a + r * i ≡ a + r * j [MOD p] := he
    have h' : i ≡ j [MOD p] :=
      Nat.ModEq.cancel_left_of_coprime hr (Nat.ModEq.add_left_cancel' a h)
    exact h'.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have hsub : (range p).image e ⊆ range p := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have heq : (range p).image e = range p :=
    eq_of_subset_of_card_le hsub (le_of_eq (card_image_iff.mpr hi).symm)
  exact (sum_image (f := f) hi).symm.trans (congrArg (fun s => ∑ j ∈ s, f j) heq)

/-- Cut a sum of length p q into p blocks of length q. -/
theorem sum_blocks (p q : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (p*q), f i) =
      ∑ k ∈ range p, ∑ j ∈ range q, f (j + q*k) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    exact sum_congr rfl (fun j _ => by rw [Nat.mul_comm, Nat.add_comm])

/-- The product modulus is positive, including the empty family. -/
theorem modulus_pos (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    0 < ∏ p ∈ D, p :=
  prod_pos (fun p hp => (hD p hp).pos)

/-- Independence of local functions on a full period of prime moduli. -/
theorem sum_full (D : Finset ℕ) (a r : ℕ)
    (hD : ∀ p ∈ D, p.Prime) (hr : ∀ p ∈ D, ¬ p ∣ r) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (∏ p ∈ D, p), ∏ p ∈ D, f p ((a + r * i) % p)) =
      ∏ p ∈ D, ∑ j ∈ range p, f p j := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    have hD' : ∀ q ∈ D, q.Prime := fun q hq => hD q (mem_insert_of_mem hq)
    have hr' : ∀ q ∈ D, ¬ q ∣ r := fun q hq => hr q (mem_insert_of_mem hq)
    have hprime := hD p (mem_insert_self _ _)
    let N := ∏ q ∈ D, q
    have hN : ¬ p ∣ N := by
      intro hd
      have hh := Nat.mem_primeFactors.mpr ⟨hprime, hd, (modulus_pos D hD').ne'⟩
      rw [Nat.primeFactors_prod hD'] at hh
      exact hp hh
    have hcop : Nat.Coprime p (r * N) :=
      (hprime.coprime_iff_not_dvd.mpr (hr p (mem_insert_self _ _))).mul_right
        (hprime.coprime_iff_not_dvd.mpr hN)
    rw [prod_insert hp, sum_blocks, prod_insert hp, ← ih hD' hr', Finset.mul_sum, sum_comm]
    refine sum_congr rfl ?_
    intro j _
    rw [← sum_affine p (a+r*j) (r*N) hprime.pos hcop (f p), Finset.sum_mul]
    refine sum_congr rfl ?_
    intro k _
    rw [prod_insert hp, show a + r * (j + N*k) = a + r*j + r*N*k by ring]
    congr 1
    refine prod_congr rfl ?_
    intro q hq
    have hdiv : q ∣ N := dvd_prod_of_mem (fun l : ℕ => l) hq
    have hzero := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv r) k)
    have heq : a + r*j + r*N*k ≡ a + r*j [MOD q] := by
      simpa using hzero.add_left (a + r*j)
    exact congrArg (f q) heq

end HD01.FourSieve.Sieve
end

-- FSLocal
section
open Finset

namespace HD01.FourSieve.Sieve

def Valid (F : ℕ → Finset ℕ) (p : ℕ) : Prop :=
  F p ⊆ range p ∧ (F p).card = 4

noncomputable def weight (p : ℕ) : ℝ := 4 / ((p : ℝ) - 4)

noncomputable def entry (F : ℕ → Finset ℕ) (p j : ℕ) : ℝ :=
  if j ∈ F p then -1 else weight p

noncomputable def value (D : Finset ℕ) (F : ℕ → Finset ℕ) (x : ℕ) : ℝ :=
  ∏ p ∈ D, entry F p (x % p)

noncomputable def coeff (D : Finset ℕ) : ℝ := ∏ p ∈ D, weight p

theorem weight_bounds {p : ℕ} (hp : 9 ≤ p) :
    0 ≤ weight p ∧ weight p ≤ 1 := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have h : (0 : ℝ) < p - 4 := by linarith
  unfold weight
  exact ⟨div_nonneg (by norm_num) h.le, (div_le_one h).mpr (by linarith)⟩

theorem coeff_nonneg (D : Finset ℕ) (hD : ∀ p ∈ D, 9 ≤ p) : 0 ≤ coeff D :=
  prod_nonneg fun p hp => (weight_bounds (hD p hp)).1

theorem abs_entry_le_one {p : ℕ} (hp : 9 ≤ p) (F : ℕ → Finset ℕ) (j : ℕ) :
    |entry F p j| ≤ 1 := by
  unfold entry
  split
  · simp
  · have hw := weight_bounds hp
    rw [abs_of_nonneg hw.1]
    exact hw.2

theorem abs_value_le_one (D : Finset ℕ) (hD : ∀ p ∈ D, 9 ≤ p) (F : ℕ → Finset ℕ) (x : ℕ) :
    |value D F x| ≤ 1 := by
  rw [value, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp => abs_entry_le_one (hD p hp) F _

theorem value_good (D : Finset ℕ) (F : ℕ → Finset ℕ) (x : ℕ)
    (hx : ∀ p ∈ D, x % p ∉ F p) : value D F x = coeff D := by
  refine prod_congr rfl ?_
  intro p hp
  exact ite_eq_right (hx p hp)

/-- A residue indicator has a complete sum determined by the size of its support. -/
theorem sum_four (F : ℕ → Finset ℕ) (p : ℕ) (hF : Valid F p) (a b : ℝ) :
    (∑ j ∈ range p, if j ∈ F p then a else b) =
      4 * a + ((p : ℝ) - 4) * b := by
  have heq : ((range p).filter fun j => j ∈ F p) = F p := by
    ext j
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨hF.1 h, h⟩⟩
  calc
    _ = ∑ j ∈ range p, (b + (if j ∈ F p then a - b else 0)) := by
      refine sum_congr rfl fun j _ => ?_
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, heq, sum_const, sum_const, card_range, hF.2,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring

theorem entry_sum (F : ℕ → Finset ℕ) (p : ℕ) (hp : 9 ≤ p) (hn : Valid F p) :
    (∑ j ∈ range p, entry F p j) = 0 := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p : ℝ) - 4 ≠ 0 := by linarith
  rw [show (∑ j ∈ range p, entry F p j) = _ from sum_four F p hn (-1) (weight p)]
  unfold weight
  field_simp
  ring

theorem entry_sq_sum (F : ℕ → Finset ℕ) (p : ℕ) (hp : 9 ≤ p) (hn : Valid F p) :
    (∑ j ∈ range p, entry F p j * entry F p j) = (p : ℝ) * weight p := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p : ℝ) - 4 ≠ 0 := by linarith
  calc
    _ = ∑ j ∈ range p, if j ∈ F p then (1 : ℝ) else weight p ^ 2 := by
      refine sum_congr rfl ?_
      intro j _
      unfold entry
      split <;> ring
    _ = _ := by
      rw [sum_four F p hn]
      unfold weight
      field_simp
      ring

noncomputable def joint (D E : Finset ℕ) (F : ℕ → Finset ℕ) (p j : ℕ) : ℝ :=
  (if p ∈ D then entry F p j else 1) * (if p ∈ E then entry F p j else 1)

theorem value_expand (D U : Finset ℕ) (h : D ⊆ U) (F : ℕ → Finset ℕ) (x : ℕ) :
    value D F x = ∏ p ∈ U, (if p ∈ D then entry F p (x % p) else 1) := by
  calc
    _ = ∏ p ∈ D, (if p ∈ D then entry F p (x % p) else 1) := by
      refine prod_congr rfl ?_
      intro p hp
      exact (ite_eq_left hp).symm
    _ = _ := prod_subset h fun _ _ hp => ite_eq_right hp

theorem value_mul (D E : Finset ℕ) (F : ℕ → Finset ℕ) (x : ℕ) :
    value D F x * value E F x =
      ∏ p ∈ D ∪ E, joint D E F p (x % p) := by
  unfold joint
  rw [prod_mul_distrib, value_expand D (D ∪ E) subset_union_left,
    value_expand E (D ∪ E) subset_union_right]

theorem joint_off_diag (D E : Finset ℕ) (hne : D ≠ E)
    (F : ℕ → Finset ℕ) (hU : ∀ p ∈ D ∪ E, 9 ≤ p ∧ Valid F p) :
    (∏ p ∈ D ∪ E, ∑ j ∈ range p, joint D E F p j) = 0 := by
  have hdiff : ∃ p, ¬ (p ∈ D ↔ p ∈ E) := by
    by_contra! hall
    exact hne (Finset.ext hall)
  obtain ⟨p, hp⟩ := hdiff
  have hmem : p ∈ D ∪ E := by
    rw [mem_union]
    by_cases hd : p ∈ D
    · exact Or.inl hd
    · right
      by_contra he
      exact hp (iff_of_false hd he)
  apply prod_eq_zero hmem
  obtain ⟨hp5, hn⟩ := hU p hmem
  rw [← entry_sum F p hp5 hn]
  refine sum_congr rfl ?_
  intro j _
  by_cases hd : p ∈ D
  · have he : p ∉ E := fun he => hp (iff_of_true hd he)
    simp [joint, hd, he]
  · have he : p ∈ E := by
      by_contra he
      exact hp (iff_of_false hd he)
    simp [joint, hd, he]

/-- On a complete period two distinct products have zero correlation.
The diagonal gives the local weight product. -/
theorem pair_full (D E : Finset ℕ) (F : ℕ → Finset ℕ) (a r : ℕ)
    (hU : ∀ p ∈ D ∪ E, p.Prime ∧ 9 ≤ p ∧ ¬ p ∣ r ∧ Valid F p) :
    (∑ i ∈ range (∏ p ∈ D ∪ E, p), value D F (a+r*i) * value E F (a+r*i)) =
      ((∏ p ∈ D ∪ E, p : ℕ) : ℝ) * (if D = E then coeff D else 0) := by
  simp_rw [value_mul]
  rw [sum_full (D ∪ E) a r (fun p hp => (hU p hp).1)
    (fun p hp => (hU p hp).2.2.1)]
  by_cases h : D = E
  · subst E
    rw [union_idempotent, ite_eq_left rfl, Nat.cast_prod, coeff, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro p hp
    have hU' := hU p (mem_union.mpr (Or.inl hp))
    simpa [joint, hp] using entry_sq_sum F p hU'.2.1 hU'.2.2.2
  · rw [ite_eq_right h, mul_zero]
    exact joint_off_diag D E h F fun p hp => ⟨(hU p hp).2.1, (hU p hp).2.2.2⟩

end HD01.FourSieve.Sieve
end

-- FSPeriod
section
open Finset

namespace HD01.FourSieve.Sieve

/-- Complete blocks contribute their mean. The only error is the last block. -/
theorem sum_partial (N M : ℕ) (hN : 0 < N) (c : ℝ) (hc : 0 ≤ c)
    (f : ℕ → ℝ) (hf : ∀ i, f i ≤ 1)
    (hperiod : ∀ b : ℕ, (∑ j ∈ range N, f (b+j)) = N * c) :
    (∑ i ∈ range M, f i) ≤ (M : ℝ) * c + N := by
  let q := M / N
  let s := M % N
  have hdec : q*N + s = M := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod M N
  have hblock (k : ℕ) : (∑ j ∈ range N, f (j+N*k)) = N * c := by
    simpa only [Nat.add_comm (N*k)] using hperiod (N*k)
  have hmain : (q : ℝ) * (N * c) ≤ M * c := by
    have hq : q*N ≤ M := by omega
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hc
  have htail : (∑ j ∈ range s, f (q*N+j)) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range s, (1 : ℝ) := sum_le_sum fun _ _ => hf _
      _ = (s : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast (Nat.mod_lt M hN).le
  calc
    _ = (∑ i ∈ range (q*N), f i) + ∑ j ∈ range s, f (q*N+j) := by
      rw [← sum_range_add, hdec]
    _ ≤ _ := by
      rw [sum_blocks]
      simp_rw [hblock]
      rw [sum_const, card_range, nsmul_eq_mul]
      exact add_le_add hmain htail

/-- The union of two admissible products has modulus at most T squared. -/
theorem modulus_le (T : ℕ) (D E : Finset ℕ)
    (hD : (∏ p ∈ D, p) ≤ T) (hE : (∏ p ∈ E, p) ≤ T)
    (hU : ∀ p ∈ D ∪ E, p.Prime) : (∏ p ∈ D ∪ E, p) ≤ T^2 := by
  have hI : 1 ≤ ∏ p ∈ D ∩ E, p :=
    modulus_pos _ fun p hp => hU p (mem_union.mpr (Or.inl (mem_inter.mp hp).1))
  calc
    _ ≤ (∏ p ∈ D ∪ E, p) * (∏ p ∈ D ∩ E, p) := Nat.le_mul_of_pos_right _ hI
    _ = (∏ p ∈ D, p) * (∏ p ∈ E, p) := prod_union_inter
    _ ≤ T^2 := by rw [sq]; exact Nat.mul_le_mul hD hE

theorem pair_partial (T : ℕ) (D E : Finset ℕ)
    (hD : (∏ p ∈ D, p) ≤ T) (hE : (∏ p ∈ E, p) ≤ T)
    (F : ℕ → Finset ℕ) (a r M : ℕ)
    (hU : ∀ p ∈ D ∪ E, p.Prime ∧ 9 ≤ p ∧ ¬ p ∣ r ∧ Valid F p) :
    (∑ i ∈ range M, value D F (a+r*i) * value E F (a+r*i)) ≤
      (M : ℝ) * (if D = E then coeff D else 0) + (T : ℝ)^2 := by
  let N := ∏ p ∈ D ∪ E, p
  have hU' : ∀ p ∈ D ∪ E, p.Prime := fun p hp => (hU p hp).1
  have hD' : ∀ p ∈ D, 9 ≤ p := fun p hp => (hU p (mem_union_left E hp)).2.1
  have hE' : ∀ p ∈ E, 9 ≤ p := fun p hp => (hU p (mem_union_right D hp)).2.1
  have hmean : 0 ≤ (if D = E then coeff D else 0) := by
    split
    · exact coeff_nonneg D hD'
    · exact le_rfl
  have hN : (N : ℝ) ≤ (T : ℝ)^2 := by exact_mod_cast modulus_le T D E hD hE hU'
  apply le_trans _ (add_le_add (le_refl _) hN)
  apply sum_partial N M (modulus_pos _ hU') _ hmean
  · intro i
    exact le_trans (le_abs_self _) (by
      rw [abs_mul]
      have hd := abs_value_le_one D hD' F (a+r*i)
      have he := abs_value_le_one E hE' F (a+r*i)
      exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans (by simpa only [one_mul] using he))
  · intro b
    simpa only [Nat.mul_add, ← Nat.add_assoc] using pair_full D E F (a+r*b) r hU

end HD01.FourSieve.Sieve
end

-- FSMoment
section
open Finset

namespace HD01.FourSieve
namespace Sieve

def family (P : Finset ℕ) (T : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun D => (∏ p ∈ D, p) ≤ T

theorem mem_family {P D : Finset ℕ} {T : ℕ} :
    D ∈ family P T ↔ D ⊆ P ∧ (∏ p ∈ D, p) ≤ T := by
  simp only [family, mem_filter, mem_powerset]

theorem sum_coeff (P : Finset ℕ) (T : ℕ) :
    (∑ D ∈ family P T, coeff D) = H 4 P T := rfl

/-- Index each product by its positive integer modulus. -/
theorem card_family (P : Finset ℕ) (T : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (family P T).card ≤ T := by
  let m := fun D : Finset ℕ => ∏ p ∈ D, p
  have hpr (D : Finset ℕ) (hD : D ∈ family P T) : ∀ p ∈ D, p.Prime :=
    fun p hp => hP p ((mem_family.mp hD).1 hp)
  have hmaps : Set.MapsTo m ↑(family P T) ↑(Icc 1 T) := by
    intro D hD
    exact mem_Icc.mpr ⟨modulus_pos D (hpr D hD), (mem_family.mp hD).2⟩
  have hinj : Set.InjOn m ↑(family P T) := by
    intro D hD E hE he
    calc
      D = (m D).primeFactors := (Nat.primeFactors_prod (hpr D hD)).symm
      _ = (m E).primeFactors := congrArg Nat.primeFactors he
      _ = E := Nat.primeFactors_prod (hpr E hE)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card_of_injOn m hmaps hinj

theorem square_expand (M : ℕ) (A : Finset (Finset ℕ)) (f : ℕ → Finset ℕ → ℝ) :
    (∑ i ∈ range M, (∑ D ∈ A, f i D)^2) =
      ∑ D ∈ A, ∑ E ∈ A, ∑ i ∈ range M, f i D * f i E := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem main_sum (P : Finset ℕ) (T M : ℕ) :
    (∑ D ∈ family P T, ∑ E ∈ family P T,
      ((M : ℝ) * (if D = E then coeff D else 0) + (T : ℝ)^2)) =
      (M : ℝ) * H 4 P T + ((family P T).card : ℝ)^2 * (T : ℝ)^2 := by
  calc
    _ = ∑ D ∈ family P T,
        ((M : ℝ) * coeff D + ((family P T).card : ℝ) * (T : ℝ)^2) := by
      refine sum_congr rfl ?_
      intro D hD
      rw [sum_add_distrib, ← Finset.mul_sum, sum_ite_eq, ite_eq_left hD, sum_const,
        nsmul_eq_mul]
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_coeff, sum_const, nsmul_eq_mul]
      ring

/-- Sum the period bound over every pair of admissible products. -/
theorem moment_le (T : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 9 ≤ p)
    (r : ℕ) (F : ℕ → Finset ℕ) (a : ℕ) (hrn : ∀ p ∈ P, ¬ p ∣ r ∧ Valid F p) (M : ℕ) :
    (∑ i ∈ range M, (∑ D ∈ family P T, value D F (a+r*i))^2) ≤
      (M : ℝ) * H 4 P T + (T : ℝ)^4 := by
  have hcard : ((family P T).card : ℝ) ≤ T := by
    exact_mod_cast card_family P T fun p hp => (hP p hp).1
  rw [square_expand M (family P T) (fun i D => value D F (a+r*i))]
  calc
    _ ≤ ∑ D ∈ family P T, ∑ E ∈ family P T,
        ((M : ℝ) * (if D = E then coeff D else 0) + (T : ℝ)^2) := by
      refine sum_le_sum fun D hD => sum_le_sum fun E hE => ?_
      obtain ⟨hDP, hd⟩ := mem_family.mp hD
      obtain ⟨hEP, he⟩ := mem_family.mp hE
      apply pair_partial T D E hd he F a r M
      intro p hp
      have hpP : p ∈ P := (mem_union.mp hp).elim (fun h => hDP h) (fun h => hEP h)
      exact ⟨(hP p hpP).1, (hP p hpP).2, hrn p hpP⟩
    _ ≤ _ := by
      rw [main_sum]
      refine add_le_add (le_refl _) ?_
      calc
        _ ≤ (T : ℝ)^2 * (T : ℝ)^2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (sq_nonneg _)
        _ = _ := by ring

/-- At every sifted index, all the factors take their positive weights. -/
theorem sieve_sharp (T : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 9 ≤ p)
    (r : ℕ) (F : ℕ → Finset ℕ) (a : ℕ) (hrn : ∀ p ∈ P, ¬ p ∣ r ∧ Valid F p) (M : ℕ)
    (S : Finset ℕ) (hS : S ⊆ range M)
    (hs : ∀ i ∈ S, ∀ p ∈ P, (a+r*i) % p ∉ F p) :
    (S.card : ℝ) * (H 4 P T)^2 ≤ (M : ℝ) * H 4 P T + (T : ℝ)^4 := by
  calc
    _ = ∑ _i ∈ S, (H 4 P T)^2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ S, (∑ D ∈ family P T, value D F (a+r*i))^2 := by
      refine sum_congr rfl ?_
      intro i hi
      rw [← sum_coeff]
      apply congrArg (fun x : ℝ => x^2)
      refine sum_congr rfl ?_
      intro D hD
      exact (value_good D F (a+r*i) fun p hp => hs i hi p ((mem_family.mp hD).1 hp)).symm
    _ ≤ ∑ i ∈ range M, (∑ D ∈ family P T, value D F (a+r*i))^2 :=
      sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
    _ ≤ _ := moment_le T P hP r F a hrn M

end Sieve

end HD01.FourSieve
end

-- FourSieve
section
/-!
A four-residue upper-bound sieve. The omitted residues can depend on p,
and all primes dividing N may be omitted from the sieve.
-/

open Finset

namespace HD01.FourSieve

theorem sieve_card (Y N M : ℕ) (hY : 2 ≤ Y) (hN : 0 < N)
    (S : Finset ℕ) (hS : S ⊆ range M)
    (hs : ∀ p : ℕ, 9 ≤ p → p ≤ Y → p.Prime → ¬ p ∣ N →
      ∃ F : Finset ℕ, F ⊆ range p ∧ F.card = 4 ∧ ∀ x ∈ S, x % p ∉ F) :
    (S.card : ℝ) ≤ C * W N * M / (Real.log Y)^4 + C * (Y : ℝ)^16 := by
  let P := primes Y N
  have hP : ∀ p ∈ P, p.Prime ∧ 9 ≤ p := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1, Lower.primes_large hp⟩
  have hex (p : ℕ) : ∃ F : Finset ℕ, p ∈ P →
      F ⊆ range p ∧ F.card = 4 ∧ ∀ x ∈ S, x % p ∉ F := by
    by_cases hp : p ∈ P
    · obtain ⟨hi,hpr,hnd⟩ := mem_filter.mp hp
      obtain ⟨F,hF⟩ := hs p (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hpr hnd
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  let F := fun p => Classical.choose (hex p)
  have hF (p : ℕ) (hp : p ∈ P) : Sieve.Valid F p ∧ ∀ x ∈ S, x % p ∉ F p := by
    have h := Classical.choose_spec (hex p) hp
    exact ⟨⟨h.1, h.2.1⟩,h.2.2⟩
  let Q := H 4 P (Y^4)
  have hm : (S.card : ℝ) * Q^2 ≤ (M : ℝ) * Q + (Y : ℝ)^16 := by
    rw [show (Y : ℝ)^16 = (↑(Y^4) : ℝ)^4 by rw [Nat.cast_pow, ← pow_mul]]
    refine Sieve.sieve_sharp (Y^4) P hP 1 F 0 (fun p hp => ?_) M S hS ?_
    · exact ⟨(hP p hp).1.not_dvd_one, (hF p hp).1⟩
    · intro i hi p hp
      simpa only [one_mul, zero_add] using (hF p hp).2 i hi
  have hq : 1 ≤ Q := H_one_le (fun p hp => (hP p hp).2)
    (Nat.one_le_pow _ _ (by omega))
  have hq₀ : 0 < Q := zero_lt_one.trans_le hq
  have hy : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hl : 0 < (Real.log Y)^4 := pow_pos (Real.log_pos hy) _
  calc
    _ ≤ (M : ℝ) / Q + (Y : ℝ)^16 := by
      apply (mul_le_mul_iff_left₀ (pow_pos hq₀ 2)).mp
      rw [add_mul, show (M : ℝ) / Q * Q^2 = (M : ℝ) * Q by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ hq₀.ne']]
      exact hm.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hq)))
    _ ≤ _ := by
      refine add_le_add ((div_le_div_iff₀ hq₀ hl).mpr ?_) (le_mul_of_one_le_left
        (by positivity) one_le_C)
      calc
        _ ≤ (M : ℝ) * (C * W N * Q) :=
          mul_le_mul_of_nonneg_left (lower_H Y N hY hN) (Nat.cast_nonneg _)
        _ = _ := by ring

end HD01.FourSieve
end
