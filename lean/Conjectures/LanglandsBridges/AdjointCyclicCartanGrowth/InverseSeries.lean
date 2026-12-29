import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Periodic

noncomputable section
open scoped Classical
namespace ACG

variable {A : Type}

namespace ChainSeries

private def count (P : List A → Prop) (n : ℕ) :=
  Nat.card {w : List A // w.length = n ∧ P w}

-- The initial letter a is fixed and does not contribute to the length.
private def continuations (R : A → A → Prop) (a : A) :=
  count (fun w => List.IsChain R (a :: w))

private theorem count_zero {P : List A → Prop} (hp : P []) : count P 0 = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun u v => Subtype.ext ?_⟩, ⟨⟨[], rfl, hp⟩⟩⟩
  exact (List.length_eq_zero_iff.mp u.2.1).trans (List.length_eq_zero_iff.mp v.2.1).symm

private def consEquiv (P : List A → Prop) (n : ℕ) :
    {w : List A // w.length = n+1 ∧ P w} ≃
      Σ a : A, {w : List A // w.length = n ∧ P (a :: w)} where
  toFun := by
    rintro ⟨w, hw, hp⟩
    cases w with
    | nil => simp at hw
    | cons a w => exact ⟨a, w, Nat.succ.inj hw, hp⟩
  invFun := fun ⟨a, w, hw, hp⟩ => ⟨a :: w, congrArg Nat.succ hw, hp⟩
  left_inv := by
    rintro ⟨w, hw, hp⟩
    cases w with
    | nil => simp at hw
    | cons a w => rfl
  right_inv := by
    rintro ⟨a, w, hw, hp⟩
    rfl

private theorem count_succ [Fintype A] (P : List A → Prop) (n : ℕ) :
    count P (n+1) = ∑ a : A, count (fun w => P (a :: w)) n := by
  let _ : ∀ a : A, Finite {w : List A // w.length = n ∧ P (a :: w)} :=
    fun a => finite_words_where n (fun w => P (a :: w))
  exact (Nat.card_congr (consEquiv P n)).trans Nat.card_sigma

private theorem continuations_succ [Fintype A] (R : A → A → Prop) (a : A) (n : ℕ) :
    continuations R a (n+1) =
      ∑ b : A, if R a b then continuations R b n else 0 := by
  unfold continuations
  rw [count_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : R a b
  · simp [count, List.isChain_cons_cons, hab]
  · rw [ite_eq_right hab]
    exact Nat.card_eq_zero.mpr (.inl ⟨fun w => hab (List.isChain_cons_cons.mp w.2.2).1⟩)

private theorem numH_reverse (R : A → A → Prop) :
    numH R = numH (fun i j => R j i) := by
  let rev : List A ≃ List A :=
    ⟨List.reverse, List.reverse, List.reverse_reverse, List.reverse_reverse⟩
  funext n
  refine Nat.card_congr (Equiv.subtypeEquiv rev ?_)
  intro w
  change w.length = n ∧ w.IsChain R ↔
    w.reverse.length = n ∧ w.reverse.IsChain (fun i j => R j i)
  rw [List.length_reverse, List.isChain_reverse]

private theorem numN_univ [Fintype A] [DecidableEq A] (N : A → A → Prop) :
    numN N Finset.univ = numH (fun i j => ¬ N i j) := by
  funext n
  simp [numN, numH, only, normal, standard]

open PowerSeries

private def gf (d : ℝ) (s : ℕ → ℕ) : PowerSeries ℝ :=
  mk (fun i => d ^ i * (s i : ℝ))

private theorem gf_rec [Fintype A] (d : ℝ) (s : ℕ → ℕ) (P : A → Prop) [DecidablePred P]
    (g : A → ℕ → ℕ) (h0 : s 0 = 1)
    (hs : ∀ n, s (n+1) = ∑ i, if P i then g i n else 0) :
    gf d s = 1 + X * (C d * ∑ i, if P i then gf d (g i) else 0) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [gf, h0]
  | succ n =>
    rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul,
      coeff_C_mul, map_sum]
    simp only [gf, coeff_mk, hs, Nat.cast_sum, pow_succ', mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P i <;> simp [hi]

private theorem gf_all [Fintype A] (d : ℝ) (R : A → A → Prop) :
    gf d (numH R) = 1 + X * (C d * ∑ i, gf d (continuations R i)) := by
  have h0 : numH R 0 = 1 := count_zero (P := standard R) List.isChain_nil
  have hs : ∀ n, numH R (n+1) = ∑ i, if True then continuations R i n else 0 := by
    intro n
    simp only [ite_true]
    exact count_succ (standard R) n
  simpa using gf_rec d (numH R) (fun _ => True) (continuations R) h0 hs

private theorem gf_after [Fintype A] (d : ℝ) (R : A → A → Prop) (a : A) :
    gf d (continuations R a) =
      1 + X * (C d * ∑ i, if R a i then gf d (continuations R i) else 0) := by
  apply gf_rec d (continuations R a) (R a) (continuations R) _ (continuations_succ R a)
  exact count_zero (P := fun w => List.IsChain R (a :: w)) (List.isChain_singleton a)

-- The double sum over joins N i j appears once for each way of counting it.
-- Grouping by i expands K, while grouping by j restores the constant term of h j.
private theorem cancellation [Fintype A] (N : A → A → Prop) (h k : A → PowerSeries ℝ)
    (H K : PowerSeries ℝ)
    (hH : H = 1 - X * ∑ i, h i)
    (hK : K = 1 + X * ∑ j, k j)
    (hh : ∀ j, h j = 1 - X * ∑ i, if N i j then h i else 0)
    (hk : ∀ i, k i = 1 + X * ∑ j, if ¬ N i j then k j else 0) :
    H * K = 1 := by
  have splitK (i : A) : K = k i + X * ∑ j, if N i j then k j else 0 := by
    rw [hK, hk, add_assoc, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : N i j <;> simp [hij]
  have sumK : (∑ i, h i) * K = ∑ j, k j := by
    calc
      (∑ i, h i) * K = (∑ i, h i * k i) +
          X * ∑ i, ∑ j, if N i j then h i * k j else 0 := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [splitK i, mul_add, mul_left_comm (h i) X]
        simp only [Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ j, k j := by
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc
          _ = (h j + X * ∑ i, if N i j then h i else 0) * k j := by
            rw [add_mul, mul_assoc]
            simp only [Finset.sum_mul, ite_mul, zero_mul]
          _ = k j := by rw [hh, sub_add_cancel, one_mul]
  rw [hH, sub_mul, one_mul, mul_assoc, sumK, hK, add_sub_cancel_right]

-- Reverse the signed chains so that both recurrences use the first letter.
private theorem gf_mul [Fintype A] (N : A → A → Prop) :
    gf (-1) (numH N) * gf 1 (numH (fun i j => ¬ N i j)) = 1 := by
  let R := fun i j => N j i
  let S := fun i j => ¬ N i j
  rw [numH_reverse N]
  refine cancellation N (fun i => gf (-1) (continuations R i))
    (fun i => gf 1 (continuations S i)) _ _ ?_ ?_ ?_ ?_
  · simpa [sub_eq_add_neg] using gf_all (-1) R
  · simpa using gf_all 1 S
  · intro j
    simpa [R, sub_eq_add_neg] using gf_after (-1) R j
  · intro i
    simpa [S] using gf_after 1 S i

private theorem hilbert_eq [Fintype A] [DecidableEq A] (N : A → A → Prop) :
    hilbert (numH N) = gf 1 (numN N Finset.univ) := by
  have h0 : numH N 0 = 1 := count_zero (P := standard N) List.isChain_nil
  have hc : constantCoeff (gf (-1) (numH N)) ≠ 0 := by simp [gf, h0]
  rw [numN_univ]
  exact (inv_eq_iff_mul_eq_one hc).mpr ((mul_comm _ _).trans (gf_mul N))

end ChainSeries

theorem hilbert_numN [Fintype A] [DecidableEq A] (N : A → A → Prop) (n : ℕ) :
    PowerSeries.coeff n (hilbert (numH N)) = (numN N Finset.univ n : ℝ) := by
  rw [ChainSeries.hilbert_eq]
  simp [ChainSeries.gf]

end ACG
