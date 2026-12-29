import Conjectures.TriangleLogSaving.Er04.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The harmonic sum up to the integer square root of T is at least half the logarithm of T.
Partition its square by the allowed prime factors D of the product of the two indices.
If p belongs to D, division by p in one of the coordinates sends a pair into the
same class or the class with p removed. Accounting for both coordinates gives
(p - 2) * mass D ≤ 2 * mass (D.erase p). The class of the empty set is controlled
by separate one-dimensional sums over the exceptional primes.
-/

namespace ER4
namespace Lower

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

lemma smooth_step (U : ℕ) (Q : Finset ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ smooth U (insert p Q), (i : ℝ)⁻¹) ≤
      loss p * ∑ i ∈ smooth U Q, (i : ℝ)⁻¹ := by
  let S := smooth U (insert p Q)
  let A := S.filter (fun i => p ∣ i)
  let C := S.filter (fun i => ¬ p ∣ i)
  let w := fun i : ℕ => (i : ℝ)⁻¹
  have hp₀ : 0 < p := by omega
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ha : (p : ℝ) * ∑ i ∈ A, w i ≤ ∑ i ∈ S, w i := by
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
      exact mem_filter.mpr ⟨quotient_mem hj' hp₀ hd,
        (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hj₀).trans hf⟩
    · intro i hi
      exact (cancel_weight hp₀ (Nat.mul_div_cancel' (mem_filter.mp hi).2)).le
    · intro i _ _
      exact inv_nonneg.mpr (Nat.cast_nonneg i)
  have hc : (∑ i ∈ C, w i) ≤ ∑ i ∈ smooth U Q, w i := by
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

/- Partition the square of the harmonic sum by the allowed prime factors of i * j. -/
def key (P : Finset ℕ) (x : ℕ × ℕ) : Finset ℕ :=
  (x.1 * x.2).primeFactors ∩ P

def fiber (U : ℕ) (P D : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 U) ×ˢ (Icc 1 U)).filter fun x => key P x = D

noncomputable def weight (x : ℕ × ℕ) : ℝ :=
  ((↑(x.1 * x.2) : ℝ))⁻¹

noncomputable def mass (U : ℕ) (P D : Finset ℕ) : ℝ :=
  ∑ x ∈ fiber U P D, weight x

lemma weight_nonneg (x : ℕ × ℕ) : 0 ≤ weight x :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

lemma swap_mem {U : ℕ} {P D : Finset ℕ} {x : ℕ × ℕ}
    (hx : x ∈ fiber U P D) : x.swap ∈ fiber U P D := by
  obtain ⟨h0, h1⟩ := mem_filter.mp hx
  obtain ⟨hi,hj⟩ := mem_product.mp h0
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩, ?_⟩
  simpa only [key, Prod.fst_swap, Prod.snd_swap, Nat.mul_comm x.2 x.1] using h1

lemma drop_mem {p U : ℕ} {P D : Finset ℕ} (hp : p.Prime) (hpP : p ∈ P) (hpD : p ∉ D)
    {x : ℕ × ℕ} (hx : x ∈ fiber U P (insert p D)) (hd : p ∣ x.1) :
    (x.1 / p, x.2) ∈ fiber U P (insert p D) ∪ fiber U P D := by
  obtain ⟨h0,h1⟩ := mem_filter.mp hx
  obtain ⟨hi,hj⟩ := mem_product.mp h0
  have hq := quotient_mem hi hp.pos hd
  have hz : (x.1 / p) * x.2 ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (mem_Icc.mp hq).1 (mem_Icc.mp hj).1)
  have he : insert p (key P (x.1 / p,x.2)) = insert p D := by
    unfold key at h1 ⊢
    rw [← h1, show x.1 * x.2 = p * (x.1 / p * x.2) by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd]]
    rw [Nat.primeFactors_mul hp.ne_zero hz, hp.primeFactors,
      Finset.singleton_union, Finset.insert_inter_of_mem hpP]
  by_cases hm : p ∈ key P (x.1 / p,x.2)
  · rw [insert_eq_of_mem hm] at he
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hq,hj⟩, he⟩))
  · have he' := congrArg (fun s : Finset ℕ => s.erase p) he
    simp only [erase_insert hm, erase_insert hpD] at he'
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hq,hj⟩, he'⟩))

lemma mass_left {p U : ℕ} {P D : Finset ℕ} (hp : p.Prime) (hpP : p ∈ P) (hpD : p ∉ D) :
    (p : ℝ) * (∑ x ∈ (fiber U P (insert p D)).filter (fun x => p ∣ x.1), weight x) ≤
      mass U P (insert p D) + mass U P D := by
  have hdis : Disjoint (fiber U P (insert p D)) (fiber U P D) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h₁ h₂
    have he := (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
    exact hpD (he ▸ (mem_insert_self p D) : p ∈ D)
  unfold mass
  rw [← sum_union hdis, Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun x : ℕ × ℕ => (x.1 / p,x.2)) ?_ ?_ ?_ ?_
  · intro x hx y hy he
    apply Prod.ext
    · exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
        ((congrArg (fun k => p * k) (congrArg Prod.fst he)).trans
          (Nat.mul_div_cancel' (mem_filter.mp hy).2))
    · have hs := congrArg Prod.snd he
      exact hs
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact drop_mem hp hpP hpD (mem_filter.mp hy).1 (mem_filter.mp hy).2
  · intro x hx
    apply le_of_eq
    apply cancel_weight hp.pos
    change p * (x.1 / p * x.2) = x.1 * x.2
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (mem_filter.mp hx).2]
  · exact fun x _ _ => weight_nonneg x

lemma mass_step {p U : ℕ} {P D : Finset ℕ} (hp : p.Prime) (hpP : p ∈ P) (hpD : p ∉ D)
    (hp₂ : 2 < p) :
    mass U P (insert p D) ≤ 2 / ((p : ℝ) - 2) * mass U P D := by
  let S := fiber U P (insert p D)
  let A := S.filter (fun x => p ∣ x.1)
  let C := S.filter (fun x => ¬ p ∣ x.1)
  have hc : (∑ x ∈ C, weight x) ≤ ∑ x ∈ A, weight x := by
    refine Finset.sum_le_sum_of_injOn Prod.swap ?_ ?_ ?_ ?_
    · exact Prod.swap_injective.injOn
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hs,hd⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨swap_mem hs, ?_⟩
      have hm : p ∈ key P y := (mem_filter.mp hs).2.symm ▸ (mem_insert_self p D)
      have hdiv : p ∣ y.1 * y.2 := Nat.dvd_of_mem_primeFactors (mem_inter.mp hm).1
      exact (hp.dvd_mul.mp hdiv).resolve_left hd
    · intro x _
      simp only [weight, Prod.fst_swap, Prod.snd_swap, Nat.mul_comm x.2 x.1, le_refl]
    · exact fun x _ _ => weight_nonneg x
  have ht : (∑ x ∈ A, weight x) + ∑ x ∈ C, weight x = mass U P (insert p D) :=
    Finset.sum_filter_add_sum_filter_not S (fun x => p ∣ x.1) weight
  have ha : (p : ℝ) * (∑ x ∈ A, weight x) ≤ mass U P (insert p D) + mass U P D :=
    mass_left hp hpP hpD
  have h2 : (2 : ℝ) < p := by exact_mod_cast hp₂
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr h2)).mpr
  have hs : mass U P (insert p D) ≤ (∑ x ∈ A, weight x) + ∑ x ∈ A, weight x :=
    ht.ge.trans (add_le_add_right hc _)
  linarith only [ha, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) p)]

lemma mass_bound (U : ℕ) (P D : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hD : D ⊆ P) : mass U P D ≤
      (∏ p ∈ D, 2 / ((p : ℝ) - 2)) * mass U P ∅ := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hpD ih =>
    have hpP := hD (mem_insert_self _ _)
    obtain ⟨hp,hp₂⟩ := hP p hpP
    have h2 : (2 : ℝ) < p := by exact_mod_cast hp₂
    rw [prod_insert hpD, mul_assoc]
    exact (mass_step hp hpP hpD hp₂).trans (mul_le_mul_of_nonneg_left
      (ih (fun _ h => hD (mem_insert_of_mem h))) (div_nonneg (by norm_num) (sub_nonneg.mpr h2.le)))

lemma key_subset (P : Finset ℕ) (x : ℕ × ℕ) : key P x ⊆ P :=
  Finset.inter_subset_right

lemma key_prod_le {U T : ℕ} (P : Finset ℕ) (hU : U * U ≤ T) {x : ℕ × ℕ}
    (hx : x ∈ (Icc 1 U) ×ˢ (Icc 1 U)) : (∏ p ∈ key P x, p) ≤ T := by
  obtain ⟨hi,hj⟩ := mem_product.mp hx
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hd : (∏ p ∈ key P x, p) ∣ x.1 * x.2 :=
    (Finset.prod_dvd_prod_of_subset (key P x) (x.1 * x.2).primeFactors
      (fun p => p) Finset.inter_subset_left).trans (Nat.prod_primeFactors_dvd _)
  exact (Nat.le_of_dvd (Nat.mul_pos hi₁ hj₁) hd).trans ((Nat.mul_le_mul hi₂ hj₂).trans hU)

lemma sum_square (A : Finset ℕ) :
    (∑ x ∈ A ×ˢ A, weight x) = (∑ i ∈ A, (i : ℝ)⁻¹) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  simp only [weight, Nat.cast_mul, mul_inv]

lemma square_bound (U T : ℕ) (P : Finset ℕ) (hU : U * U ≤ T)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    (∑ i ∈ Icc 1 U, (i : ℝ)⁻¹) ^ 2 ≤ H P T * mass U P ∅ := by
  let L := P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ T)
  have hm : ∀ x ∈ (Icc 1 U) ×ˢ (Icc 1 U), key P x ∈ L :=
    fun x hx => mem_filter.mpr ⟨mem_powerset.mpr (key_subset P x), key_prod_le P hU hx⟩
  calc
    _ = ∑ D ∈ L, mass U P D := (sum_square _).symm.trans
      (Finset.sum_fiberwise_of_maps_to hm weight).symm
    _ ≤ ∑ D ∈ L, (∏ p ∈ D, 2 / ((p : ℝ) - 2)) * mass U P ∅ :=
      Finset.sum_le_sum fun D hD => mass_bound U P D hP (mem_powerset.mp (mem_filter.mp hD).1)
    _ = H P T * mass U P ∅ := by rw [← Finset.sum_mul]; rfl

lemma H_nonneg (P : Finset ℕ) (T : ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    0 ≤ H P T := by
  unfold H
  refine Finset.sum_nonneg (fun D hD => Finset.prod_nonneg (fun p hp => ?_))
  have h2 := (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)).2
  have h2' : (2 : ℝ) < p := by exact_mod_cast h2
  exact div_nonneg (by norm_num) (sub_nonneg.mpr h2'.le)

lemma empty_bound (U : ℕ) (P Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (hcov : ∀ p : ℕ, p.Prime → p ≤ U → p ∉ P → p ∈ Q) :
    mass U P ∅ ≤ (∏ p ∈ Q, loss p) ^ 2 := by
  have hsub : fiber U P ∅ ⊆ smooth U Q ×ˢ smooth U Q := by
    intro x hx
    obtain ⟨h0,h1⟩ := mem_filter.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp h0
    have hz : x.1 * x.2 ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (mem_Icc.mp hi).1 (mem_Icc.mp hj).1)
    have hf : ∀ k ∈ Icc 1 U, k ∣ x.1 * x.2 → k.primeFactors ⊆ Q := by
      intro k hk hd p hp
      refine hcov p (Nat.prime_of_mem_primeFactors hp)
        ((Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hk).2) ?_
      intro hm
      have hm' : p ∈ key P x := mem_inter.mpr ⟨Nat.primeFactors_mono hd hz hp,hm⟩
      rw [h1] at hm'
      exact notMem_empty _ hm'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,hf _ hi (dvd_mul_right _ _)⟩,
      mem_filter.mpr ⟨hj,hf _ hj (dvd_mul_left _ _)⟩⟩
  calc
    _ ≤ ∑ x ∈ smooth U Q ×ˢ smooth U Q, weight x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => weight_nonneg x)
    _ = (∑ i ∈ smooth U Q, (i : ℝ)⁻¹) ^ 2 := sum_square _
    _ ≤ (∏ p ∈ Q, loss p) ^ 2 := pow_le_pow_left₀
      (Finset.sum_nonneg (fun _ _ => by positivity)) (smooth_bound U Q hQ) 2

lemma log_square (T : ℕ) (hT : 2 ≤ T) :
    (Real.log T) ^ 2 ≤ 4 * (∑ i ∈ Icc 1 T.sqrt, (i : ℝ)⁻¹) ^ 2 := by
  have h₁ : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have h₂ : (T : ℝ) ≤ ((↑(T.sqrt + 1) : ℝ) ^ 2) := by
    exact_mod_cast (Nat.lt_succ_sqrt' T).le
  have h₃ := Real.log_le_log (by linarith : 0 < (T : ℝ)) h₂
  rw [Real.log_pow, Nat.cast_ofNat] at h₃
  have h₄ := log_add_one_le_harmonic T.sqrt
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h₄
  calc
    _ ≤ (2 * ∑ i ∈ Icc 1 T.sqrt, (i : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg h₁) (h₃.trans
        (mul_le_mul_of_nonneg_left h₄ (by norm_num))) 2
    _ = _ := by ring

/- The exceptional primes dividing n are accounted for by sigma.
   Besides these primes we lose at most three small numbers and four points of R. -/
def primesN (T n : ℕ) : Finset ℕ :=
  (Icc 3 T).filter (fun p => p.Prime ∧ p ∣ n)

def extra (T n : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (Icc 2 4 ∪ R).filter (fun p => 2 ≤ p ∧ p ∉ primesN T n)

lemma primesN_lower {T n p : ℕ} (hp : p ∈ primesN T n) : 3 ≤ p :=
  (mem_Icc.mp (mem_filter.mp hp).1).1

lemma loss_le_sigma (T n : ℕ) : (∏ p ∈ primesN T n, loss p) ≤ sigma n T := by
  apply Finset.prod_le_prod₀
  · intro p hp
    exact zero_le_one.trans (one_le_loss (le_trans (by norm_num) (primesN_lower hp)))
  · intro p hp
    have h : (3 : ℝ) ≤ p := by exact_mod_cast primesN_lower hp
    unfold loss
    apply (div_le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1) (by linarith : 0 < (p : ℝ) - 2)).mpr
    linarith

lemma loss_extra (T n : ℕ) (R : Finset ℕ) (hR : R.card ≤ 4) :
    (∏ p ∈ extra T n R, loss p) ≤ 128 := by
  have hcard : (extra T n R).card ≤ 7 := by
    have hsmall : (Icc 2 4 : Finset ℕ).card = 3 := by decide
    exact (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (by omega))
  calc
    _ ≤ ∏ _p ∈ extra T n R, (2 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact zero_le_one.trans (one_le_loss (mem_filter.mp hp).2.1)
      · intro p hp
        have h₂ : 2 ≤ p := (mem_filter.mp hp).2.1
        have h : (2 : ℝ) ≤ p := by exact_mod_cast h₂
        exact (div_le_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)
    _ = (2 : ℝ) ^ (extra T n R).card := Finset.prod_const _
    _ ≤ (2 : ℝ) ^ 7 := pow_le_pow_right₀ (by norm_num) hcard
    _ = _ := by norm_num

lemma excluded_bound (T n : ℕ) (R : Finset ℕ) (B : ℝ) (hR : R.card ≤ 4)
    (hB : 1 ≤ B) (hs : sigma n T ≤ B) :
    mass T.sqrt (primesFor T n R) ∅ ≤ (B * 128) ^ 2 := by
  let Q := primesN T n ∪ extra T n R
  have hQ : ∀ p ∈ Q, 2 ≤ p := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact le_trans (by norm_num) (primesN_lower h)
    · exact (mem_filter.mp h).2.1
  have hcov : ∀ p : ℕ, p.Prime → p ≤ T.sqrt → p ∉ primesFor T n R → p ∈ Q := by
    intro p hp hU hnot
    have hT := hU.trans (Nat.sqrt_le_self T)
    by_cases hn : p ∈ primesN T n
    · exact mem_union.mpr (Or.inl hn)
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨?_, hp.two_le, hn⟩))
    by_cases hsmall : p ≤ 4
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hp.two_le,hsmall⟩))
    refine mem_union.mpr (Or.inr ?_)
    by_contra hr
    have hd : ¬p ∣ n := fun h => hn (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,hT⟩, hp, h⟩)
    exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hT⟩, hp, hd, hr⟩)
  have hdis : Disjoint (primesN T n) (extra T n R) :=
    Finset.disjoint_left.mpr (fun _ hp he => (mem_filter.mp he).2.2 hp)
  have hnon : ∀ p ∈ Q, 0 ≤ loss p := fun p hp => zero_le_one.trans (one_le_loss (hQ p hp))
  refine (empty_bound T.sqrt (primesFor T n R) Q hQ hcov).trans
    (pow_le_pow_left₀ (Finset.prod_nonneg hnon) ?_ 2)
  unfold Q
  rw [Finset.prod_union hdis]
  exact mul_le_mul ((loss_le_sigma T n).trans hs) (loss_extra T n R hR)
    (Finset.prod_nonneg (fun p hp => hnon p (mem_union.mpr (Or.inr hp)))) (zero_le_one.trans hB)

end Lower

open Lower in
theorem lower_H (T n : ℕ) (R : Finset ℕ) (B : ℝ) (hT : 2 ≤ T) (hR : R.card ≤ 4)
    (hB : 1 ≤ B) (hs : sigma n T ≤ B) :
    (Real.log T)^2 ≤ 1000000 * B^2 * H (primesFor T n R) T := by
  let P := primesFor T n R
  have hP : ∀ p ∈ P, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨hI,hp',_⟩ := Finset.mem_filter.mp hp
    have h := (Finset.mem_Icc.mp hI).1
    exact ⟨hp',by omega⟩
  have hH := H_nonneg P T hP
  calc
    _ ≤ 4 * (∑ i ∈ Finset.Icc 1 T.sqrt, (i : ℝ)⁻¹) ^ 2 := log_square T hT
    _ ≤ 4 * (H P T * mass T.sqrt P ∅) :=
      mul_le_mul_of_nonneg_left (square_bound T.sqrt T P (Nat.sqrt_le T) hP) (by norm_num)
    _ ≤ 4 * (H P T * (B * 128) ^ 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (excluded_bound T n R B hR hB hs) hH) (by norm_num)
    _ = 65536 * B^2 * H P T := by ring
    _ ≤ 1000000 * B^2 * H P T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg B)) hH

end ER4
