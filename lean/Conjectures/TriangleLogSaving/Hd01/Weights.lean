import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- FSBasic
section
/-! Basic weights for an upper-bound sieve of dimension four. -/

open Finset

namespace HD01.FourSieve

noncomputable def W (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + 30 / (p : ℝ))

noncomputable def C : ℝ := Real.exp 30 + 128 ^ 4

theorem one_le_C : 1 ≤ C := by
  unfold C
  linarith [Real.exp_pos 30]

theorem one_le_W (n : ℕ) : 1 ≤ W n := by
  apply Finset.one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (by positivity)

theorem W_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    W (a * b) ≤ W a * W b := by
  unfold W
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  refine le_mul_of_one_le_right (prod_nonneg (fun _ _ => by positivity)) ?_
  apply Finset.one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (by positivity)

theorem W_prime {p : ℕ} (hp : p.Prime) : W p ≤ 32 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [W, hp.primeFactors, prod_singleton]
  have h' : 30 / (p : ℝ) ≤ 31 :=
    (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)
  linarith

def primes (Y N : ℕ) : Finset ℕ :=
  (Icc 9 Y).filter fun p => p.Prime ∧ ¬ p ∣ N

noncomputable def w (c : ℝ) (p : ℕ) : ℝ := c / ((p : ℝ) - c)

noncomputable def H (c : ℝ) (P : Finset ℕ) (T : ℕ) : ℝ :=
  ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ T), ∏ p ∈ D, w c p

end HD01.FourSieve
end

-- FSConvolution
section
/-!
The four-dimensional sieve sum with level Y⁴ dominates the fourth power of
the one-dimensional sum with level Y. We insert one prime at a time.
The two terms in which it occurs once and the term in which it occurs twice
all fit in the same smaller level, since we keep only the union of the supports.
-/

open Finset

namespace HD01.FourSieve

theorem H_insert (c : ℝ) (P : Finset ℕ) {p : ℕ} (h : p ∉ P) (hp : 0 < p) (T : ℕ) :
    H c (insert p P) T = H c P T + w c p * H c P (T / p) := by
  unfold H
  simp only [Finset.sum_filter]
  rw [sum_powerset_insert h, Finset.mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun D hD => ?_)
  have hd : p ∉ D := fun hm => h (mem_powerset.mp hD hm)
  rw [prod_insert hd, prod_insert hd, Nat.mul_comm p]
  simp only [Nat.le_div_iff_mul_le hp, mul_ite, mul_zero]

theorem w_nonneg {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 4) {p : ℕ} (hp : 9 ≤ p) :
    0 ≤ w c p := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg hc (by linarith)

theorem H_nonneg {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 4) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 9 ≤ p) (T : ℕ) : 0 ≤ H c P T := by
  apply sum_nonneg
  intro D hD
  exact prod_nonneg fun p hp => w_nonneg hc hc' (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp))

theorem H_one_le {P : Finset ℕ} (hP : ∀ p ∈ P, 9 ≤ p) {T : ℕ} (hT : 1 ≤ T) :
    1 ≤ H 4 P T := by
  unfold H
  have h : (∅ : Finset ℕ) ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ T) := by
    simp [hT]
  rw [← Finset.prod_empty (f := w 4)]
  refine single_le_sum (f := fun D : Finset ℕ => ∏ p ∈ D, w 4 p) (fun D hD => ?_) h
  refine prod_nonneg fun p hp => ?_
  exact w_nonneg (by norm_num) le_rfl (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp))

theorem H_mono {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 4) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 9 ≤ p) {A B : ℕ} (h : A ≤ B) : H c P A ≤ H c P B := by
  refine sum_le_sum_of_subset_of_nonneg (fun D hD => ?_) (fun D hD _ => ?_)
  · obtain ⟨hm,hd⟩ := mem_filter.mp hD
    exact mem_filter.mpr ⟨hm, hd.trans h⟩
  · exact prod_nonneg fun p hp => w_nonneg hc hc' (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp))

theorem w_double {c : ℝ} (hc : c ≤ 2) {p : ℕ} (hp : 9 ≤ p) :
    w c p + w c p + w c p * w c p ≤ w (2*c) p := by
  have h : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (0 : ℝ) < p - c := by linarith
  have h₂ : (0 : ℝ) < p - 2*c := by linarith
  unfold w
  apply (le_div_iff₀ h₂).mpr
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg c) (Nat.cast_nonneg (α := ℝ) p)]

theorem H_mul {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 2) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 9 ≤ p) (A B : ℕ) :
    H c P A * H c P B ≤ H (2*c) P (A*B) := by
  induction P using Finset.induction_on generalizing A B with
  | empty =>
    by_cases ha : A = 0
    · simp [H, Finset.sum_filter, ha]
    by_cases hb : B = 0
    · simp [H, Finset.sum_filter, hb]
    simp [H, Finset.sum_filter, Nat.one_le_iff_ne_zero, ha, hb]
  | @insert p P h ih =>
    have hp := hP p (mem_insert_self _ _)
    have hp₀ : 0 < p := by omega
    have hP' : ∀ q ∈ P, 9 ≤ q := fun q hq => hP q (mem_insert_of_mem hq)
    have hj {a b : ℕ} (hab : a*b ≤ A*B/p) :
        H c P a * H c P b ≤ H (2*c) P (A*B/p) :=
      (ih hP' a b).trans (H_mono (by linarith) (by linarith) hP' hab)
    have h₁ : A / p * B ≤ A * B / p := by
      apply (Nat.le_div_iff_mul_le hp₀).mpr
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have h₂ : A * (B / p) ≤ A * B / p := by
      apply (Nat.le_div_iff_mul_le hp₀).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have h₃ : A / p * (B / p) ≤ A * B / p :=
      (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans h₁
    have hw := w_nonneg hc (by linarith) hp
    rw [H_insert c P h hp₀ A, H_insert c P h hp₀ B, H_insert (2*c) P h hp₀ (A*B)]
    calc
      _ = H c P A * H c P B +
          (w c p * (H c P (A/p) * H c P B) + w c p * (H c P A * H c P (B/p)) +
            (w c p * w c p) * (H c P (A/p) * H c P (B/p))) := by ring
      _ ≤ H (2*c) P (A*B) + (w c p + w c p + w c p * w c p) * H (2*c) P (A*B/p) := by
        rw [add_mul, add_mul]
        exact add_le_add (ih hP' A B) (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hj h₁) hw) (mul_le_mul_of_nonneg_left (hj h₂) hw))
          (mul_le_mul_of_nonneg_left (hj h₃) (mul_nonneg hw hw)))
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (w_double hc' hp)
        (H_nonneg (by linarith) (by linarith) hP' _))

theorem H_four (P : Finset ℕ) (hP : ∀ p ∈ P, 9 ≤ p) (Y : ℕ) :
    H 1 P Y ^ 4 ≤ H 4 P (Y ^ 4) := by
  have h₁ := H_mul (c := 1) (by norm_num) (by norm_num) P hP Y Y
  have h₂ := H_mul (c := 2) (by norm_num) (by norm_num) P hP (Y*Y) (Y*Y)
  norm_num only [mul_one, show (2 : ℝ)*2 = 4 by norm_num] at h₁ h₂
  have h₀ := H_nonneg (c := 1) (by norm_num) (by norm_num) hP Y
  rw [show Y ^ 4 = (Y*Y)*(Y*Y) by ring, show H 1 P Y ^ 4 =
    (H 1 P Y * H 1 P Y)^2 by ring]
  exact (pow_le_pow_left₀ (mul_nonneg h₀ h₀) h₁ 2).trans (by rw [sq]; exact h₂)

end HD01.FourSieve
end

-- FSSmooth
section
/-!
We majorize a harmonic sum by a truncated sieve sum times the product of
the local factors for omitted primes. On introducing a prime p, division by p
sends its multiples into a shorter interval with the same allowed primes.
-/

namespace HD01.FourSieve.Lower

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

end HD01.FourSieve.Lower
end

-- FSWeight
section
/-!
Divisor expansion of W and two uniform mean estimates.
The elementary bound ∑_{p ≥ 2} 1/p² ≤ 1 is enough.
-/

open Finset

namespace HD01.FourSieve
namespace Mean

lemma series_le (n : ℕ) :
    (∑ p ∈ Icc 2 (n+1), 30 / (p : ℝ) / p) ≤ 30 - 30 / (↑(n+1) : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have he : (Icc 2 (n.succ + 1)) = insert (n.succ + 1) (Icc 2 (n+1)) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    have hnot : n.succ + 1 ∉ Icc 2 (n+1) := by
      rw [mem_Icc]
      omega
    rw [he, sum_insert hnot]
    have ht : (30 : ℝ) / ↑(n.succ + 1) / ↑(n.succ + 1) ≤
        30 / ↑(n+1) - 30 / ↑(n.succ+1) := by
      push_cast
      field_simp
      linarith
    linarith

lemma product_le (n : ℕ) :
    (∏ p ∈ Icc 2 n, (1 + 30 / (p : ℝ) / p)) ≤ C := by
  refine (Real.prod_one_add_le_exp_sum _ (fun p : ℕ => show 0 ≤ (30 : ℝ) / p / p by positivity)).trans ?_
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 128^4))
  apply Real.exp_le_exp.mpr
  refine le_trans ?_ ((series_le n).trans (sub_le_self _ (by positivity)))
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp hp).1,(mem_Icc.mp hp).2.trans (Nat.le_succ n)⟩
  · exact fun _ _ _ => by positivity

lemma expansion {i n : ℕ} (hi : i ∈ Icc 1 n) :
    W i ≤ ∑ D ∈ (Icc 2 n).powerset.filter (fun D => (∏ p ∈ D, p) ∣ i),
      ∏ p ∈ D, 30 / (p : ℝ) := by
  rw [W, prod_one_add]
  apply sum_le_sum_of_subset_of_nonneg
  · intro D hD
    have h := mem_powerset.mp hD
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (h hp)).two_le,
        (Nat.le_of_mem_primeFactors (h hp)).trans (mem_Icc.mp hi).2⟩
    · exact (Finset.prod_dvd_prod_of_subset D i.primeFactors (fun p => p) h).trans
        (Nat.prod_primeFactors_dvd i)
  · exact fun _ _ _ => prod_nonneg (fun _ _ => by positivity)

lemma weighted (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hdiv : ∀ d : ℕ, 0 < d → (d : ℝ) * ∑ i ∈ (Icc 1 n).filter (fun i => d ∣ i), f i ≤
      ∑ i ∈ Icc 1 n, f i) :
    (∑ i ∈ Icc 1 n, W i * f i) ≤ C * ∑ i ∈ Icc 1 n, f i := by
  let P := Icc 2 n
  let m := fun D : Finset ℕ => ∏ p ∈ D, p
  let b := fun D : Finset ℕ => ∏ p ∈ D, 30 / (p : ℝ)
  let s := ∑ i ∈ Icc 1 n, f i
  calc
    _ ≤ ∑ i ∈ Icc 1 n, ∑ D ∈ P.powerset,
        if m D ∣ i then b D * f i else 0 := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (expansion hi) (hf i)
    _ ≤ ∑ D ∈ P.powerset, (∏ p ∈ D, 30 / (p : ℝ) / p) * s := by
      rw [sum_comm]
      refine sum_le_sum fun D hD => ?_
      have hm : 0 < m D := prod_pos fun p hp =>
        lt_of_lt_of_le (by norm_num : 0 < 2) (mem_Icc.mp (mem_powerset.mp hD hp)).1
      have hb : 0 ≤ b D := prod_nonneg fun _ _ => by positivity
      have ht : (∑ i ∈ (Icc 1 n).filter (fun i => m D ∣ i), f i) ≤ s / ↑(m D) := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < m D)).mpr
        rw [mul_comm]
        exact hdiv _ hm
      rw [← sum_filter, ← Finset.mul_sum, prod_div_distrib, ← Nat.cast_prod]
      refine (mul_le_mul_of_nonneg_left ht hb).trans_eq ?_
      change b D * (s / (m D : ℝ)) = b D / (m D : ℝ) * s
      ring
    _ = (∏ p ∈ P, (1 + 30 / (p : ℝ) / p)) * s := by rw [← Finset.sum_mul, prod_one_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (product_le n) (sum_nonneg fun i _ => hf i)

lemma div_inj (n d : ℕ) :
    Set.InjOn (fun i => i / d) ↑((Icc 1 n).filter fun i => d ∣ i) := by
  intro i hi j hj he
  exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
    ((congrArg (fun k => d * k) he).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))

lemma div_mem {i n d : ℕ} (hd : 0 < d)
    (hi : i ∈ (Icc 1 n).filter fun i => d ∣ i) : i / d ∈ Icc 1 (n / d) := by
  obtain ⟨hi',hdi⟩ := mem_filter.mp hi
  exact mem_Icc.mpr ⟨(mem_Icc.mp (Lower.quotient_mem hi' hd hdi)).1,
    Nat.div_le_div_right (mem_Icc.mp hi').2⟩

end Mean

open Mean in
theorem sum_W (n : ℕ) : (∑ i ∈ Icc 1 n, W i) ≤ C * n := by
  have h := weighted n (fun _ => 1) (fun _ => zero_le_one)
  have hdiv (d : ℕ) (hd : 0 < d) :
      (d : ℝ) * ∑ _i ∈ (Icc 1 n).filter (fun i => d ∣ i), (1 : ℝ) ≤
        ∑ _i ∈ Icc 1 n, (1 : ℝ) := by
    have hc : ((Icc 1 n).filter (fun i => d ∣ i)).card ≤ (Icc 1 (n / d)).card :=
      card_le_card_of_injOn (fun i => i / d) (fun _ hi => div_mem hd hi) (div_inj n d)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast (Nat.mul_le_mul_left d hc).trans (Nat.mul_div_le n d)
  simpa using h hdiv

open Mean in
theorem sum_W_div (n : ℕ) :
    (∑ i ∈ Icc 1 n, W i / (i : ℝ)) ≤ C * (1 + Real.log n) := by
  have hdiv (d : ℕ) (hd : 0 < d) :
      (d : ℝ) * ∑ i ∈ (Icc 1 n).filter (fun i => d ∣ i), (i : ℝ)⁻¹ ≤
        ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun i => i / d) (div_inj n d) ?_ ?_ ?_
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact Lower.quotient_mem (mem_filter.mp hj).1 hd (mem_filter.mp hj).2
    · exact fun _ hi => (Lower.cancel_weight hd (Nat.mul_div_cancel' (mem_filter.mp hi).2)).le
    · exact fun _ _ _ => by positivity
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simp only [div_eq_mul_inv]
  exact (weighted n (fun i => (i : ℝ)⁻¹) (fun _ => by positivity) hdiv).trans
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans one_le_C))

end HD01.FourSieve
end
