import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma dvd_sub_of_mod_eq (a b m : ℕ) (hle : b ≤ a) (h : a % m = b % m) : m ∣ a - b := by
  refine ⟨a / m - b / m, ?_⟩
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hdiv : b / m ≤ a / m := Nat.div_le_div_right hle
  rw [Nat.mul_sub_left_distrib]
  omega

private lemma two_le_pow2 (b : ℕ) (hb : 1 ≤ b) : 2 ≤ 2 ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [pow_add, pow_one]
  have := Nat.two_pow_pos k
  omega

private def T' (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def V' (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T' y) k
private def F' (n k z : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ n * z)).filter (fun x =>
    V' n x = z ∧ ((Finset.range n).filter (fun j => V' j x % 2 = 1)).card = k)).card
private def q' (j : ℕ) : ℕ := 2 * 3 ^ (j - 1)
private def a' (j h z : ℕ) : ℤ := if j = 0 then 1 else ((q' j * F' h j z : ℕ) : ℤ)
private def E' (j h z : ℕ) : ℤ := a' j h z - a' j (h - 1) z - a' (j - 1) (h - 1) z
private def X' (u : ℕ) : ℤ := if u % 3 = 1 then 1 else if u % 3 = 2 then -1 else 0
private def J' (i u : ℕ) : ℤ := if 3 ^ i ∣ u then X' (u / 3 ^ i) else 0

private lemma V'_le_bound (n x : ℕ) : x ≤ 2 ^ n * V' n x := by
  induction n with
  | zero => simp [V']
  | succ n ih =>
    have hT : ∀ y : ℕ, y ≤ 2 * T' y := by
      intro y
      unfold T'
      by_cases hy : y % 2 = 0
      · simp only [hy, ↓reduceIte]
        omega
      · simp only [hy, ↓reduceIte]
        omega
    calc
      x ≤ 2 ^ n * V' n x := ih
      _ ≤ 2 ^ n * (2 * T' (V' n x)) := Nat.mul_le_mul_left _ (hT (V' n x))
      _ = 2 ^ (n + 1) * V' (n + 1) x := by
        change 2 ^ n * (2 * T' (V' n x)) = 2 ^ (n + 1) * T' (V' n x)
        ring

private lemma F'_zero (k z : ℕ) (hz : 1 ≤ z) : F' 0 k z = if k = 0 then 1 else 0 := by
  unfold F'
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      and_true, ↓reduceIte]
    have hset : (Finset.Icc 1 z).filter (fun x => V' 0 x = z) = {z} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      change (1 ≤ x ∧ x ≤ z) ∧ x = z ↔ x = z
      omega
    rw [hset, Finset.card_singleton]
  · simp only [hk, ↓reduceIte, pow_zero, one_mul, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => hk h.2.symm)

private lemma F'_succ (n k z : ℕ) (hz : 1 ≤ z) :
    F' (n + 1) k z =
      F' n k (2 * z) + if 1 ≤ k ∧ z % 3 = 2 then F' n (k - 1) ((2 * z - 1) / 3) else 0 := by
  unfold F'
  set S := (Finset.Icc 1 (2 ^ (n + 1) * z)).filter (fun x =>
    V' (n + 1) x = z ∧ ((Finset.range (n + 1)).filter (fun j => V' j x % 2 = 1)).card = k)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun x => V' n x % 2 = 0)]
  congr 1
  · congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.range_add_one, Finset.filter_insert]
    have hV : V' (n + 1) x = T' (V' n x) := rfl
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, hT, hc⟩, hev⟩
      refine ⟨⟨hx1, ?_⟩, ?_, ?_⟩
      · calc x ≤ 2 ^ (n + 1) * z := hx2
          _ = 2 ^ n * (2 * z) := by ring
      · rw [hV, T'] at hT
        simp only [hev, ↓reduceIte] at hT
        omega
      · have hne : ¬(V' n x % 2 = 1) := by omega
        simp only [hne, ↓reduceIte] at hc
        exact hc
    · rintro ⟨⟨hx1, hx2⟩, hVn, hc⟩
      have hev : V' n x % 2 = 0 := by omega
      refine ⟨⟨⟨hx1, ?_⟩, ?_, ?_⟩, hev⟩
      · calc x ≤ 2 ^ n * (2 * z) := hx2
          _ = 2 ^ (n + 1) * z := by ring
      · rw [hV, T', hVn]
        simp only [show (2 * z) % 2 = 0 by omega, ↓reduceIte]
        omega
      · have hne : ¬(V' n x % 2 = 1) := by omega
        simp only [hne, ↓reduceIte]
        exact hc
  · by_cases hcond : 1 ≤ k ∧ z % 3 = 2
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.range_add_one, Finset.filter_insert]
      have hV : V' (n + 1) x = T' (V' n x) := rfl
      have hn_not : n ∉ (Finset.range n).filter (fun j => V' j x % 2 = 1) := by
        simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and,
          not_false_eq_true]
      constructor
      · rintro ⟨⟨⟨hx1, _⟩, hT, hc⟩, hodd0⟩
        have hodd : V' n x % 2 = 1 := by omega
        have hVn : V' n x = (2 * z - 1) / 3 := by
          rw [hV, T'] at hT
          simp only [hodd0, ↓reduceIte] at hT
          omega
        refine ⟨⟨hx1, ?_⟩, hVn, ?_⟩
        · rw [← hVn]
          exact V'_le_bound n x
        · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem hn_not] at hc
          omega
      · rintro ⟨⟨hx1, hx2⟩, hVn, hc⟩
        have hodd : V' n x % 2 = 1 := by omega
        have hodd0 : ¬(V' n x % 2 = 0) := by omega
        refine ⟨⟨⟨hx1, ?_⟩, ?_, ?_⟩, hodd0⟩
        · calc x ≤ 2 ^ n * ((2 * z - 1) / 3) := hx2
            _ ≤ 2 ^ n * (2 * z) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 ^ (n + 1) * z := by ring
        · rw [hV, T', hVn]
          simp only [show ¬((2 * z - 1) / 3 % 2 = 0) by omega, ↓reduceIte]
          omega
        · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem hn_not]
          omega
    · simp only [hcond, ↓reduceIte]
      have hemp : S.filter (fun x => ¬V' n x % 2 = 0) = ∅ := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.range_add_one, Finset.filter_insert,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hT, hc⟩, hodd0⟩
        have hV : V' (n + 1) x = T' (V' n x) := rfl
        have hodd : V' n x % 2 = 1 := by omega
        have hz2 : z % 3 = 2 := by
          rw [hV, T'] at hT
          simp only [hodd0, ↓reduceIte] at hT
          omega
        have hk1 : 1 ≤ k := by
          have hn_not : n ∉ (Finset.range n).filter (fun j => V' j x % 2 = 1) := by
            simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and,
              not_false_eq_true]
          simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem hn_not] at hc
          omega
        exact hcond ⟨hk1, hz2⟩
      rw [hemp, Finset.card_empty]

private lemma F'_zero_k (n z : ℕ) (hz : 1 ≤ z) : F' n 0 z = 1 := by
  induction n generalizing z with
  | zero => simp [F'_zero 0 z hz]
  | succ n ih =>
    rw [F'_succ n 0 z hz]
    have h0 : ¬(1 ≤ 0 ∧ z % 3 = 2) := by omega
    simp only [h0, ↓reduceIte, Nat.add_zero]
    exact ih (2 * z) (by omega)

private lemma F'_gt (n k z : ℕ) (hz : 1 ≤ z) (h : n < k) : F' n k z = 0 := by
  induction n generalizing k z with
  | zero =>
    rw [F'_zero k z hz]
    have : k ≠ 0 := by omega
    simp only [this, ↓reduceIte]
  | succ n ih =>
    rw [F'_succ n k z hz, ih k (2 * z) (by omega) (by omega)]
    by_cases hc : 1 ≤ k ∧ z % 3 = 2
    · simp only [hc.1, hc.2, and_self, ↓reduceIte, zero_add]
      exact ih (k - 1) ((2 * z - 1) / 3) (by omega) (by omega)
    · simp only [hc, ↓reduceIte, add_zero]

private lemma E'_one_formula (h z : ℕ) (hh : 1 ≤ h) (hz : 1 ≤ z) :
    E' 1 h z = 2 * (if (2 ^ h * z) % 3 = 1 then 1 else 0) - 1 := by
  have ha1 : ∀ n w : ℕ, 1 ≤ w →
      F' (n + 1) 1 w = F' n 1 w + (if (2 ^ n * w) % 3 = 2 then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      rw [F'_succ 0 1 w hw, F'_zero 1 (2 * w) (by omega), F'_zero 1 w hw]
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, le_refl, true_and, pow_zero, one_mul,
        Nat.sub_self, Nat.zero_add]
      by_cases hw2 : w % 3 = 2
      · simp only [hw2, ↓reduceIte]
        rw [F'_zero_k 0 _ (by omega)]
      · simp only [hw2, ↓reduceIte]
    | succ n ih =>
      intro w hw
      rw [F'_succ (n + 1) 1 w hw, F'_succ n 1 w hw, ih (2 * w) (by omega)]
      have hpow : 2 ^ (n + 1) * w = 2 ^ n * (2 * w) := by ring
      rw [hpow]
      by_cases h2 : w % 3 = 2
      · simp only [le_refl, h2, and_self, ↓reduceIte, Nat.sub_self]
        rw [F'_zero_k (n + 1) _ (by omega), F'_zero_k n _ (by omega)]
        omega
      · simp only [le_refl, h2, and_false, ↓reduceIte, Nat.add_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hh
  unfold E' a' q'
  simp only [Nat.sub_self, Nat.add_sub_cancel, ↓reduceIte, pow_zero, mul_one]
  rw [ha1 n z hz]
  have hmod : (2 ^ (n + 1) * z) % 3 = 1 ↔ (2 ^ n * z) % 3 = 2 := by
    have : 2 ^ (n + 1) * z = 2 * (2 ^ n * z) := by ring
    rw [this]
    omega
  by_cases hm : (2 ^ n * z) % 3 = 2
  · have hm' : (2 ^ (n + 1) * z) % 3 = 1 := hmod.mpr hm
    simp only [hm, hm', ↓reduceIte]
    omega
  · have hm' : ¬((2 ^ (n + 1) * z) % 3 = 1) := fun hx => hm (hmod.mp hx)
    simp only [hm, hm', ↓reduceIte]
    omega

private lemma E'_step_two (h z : ℕ) (hh : 1 ≤ h) (hz : 1 ≤ z) :
    E' 2 (h + 1) z =
      E' 2 h (2 * z) +
        if z % 3 = 2 then 6 * (if (2 ^ h * ((2 * z - 1) / 3)) % 3 = 1 then 1 else 0) - 2 else 0 := by
  have hq2 : q' 2 = 6 := by decide
  have hq1 : q' 1 = 2 := by decide
  unfold E' a'
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hq2, hq1]
  have hF2a : F' (h + 1) 2 z = F' h 2 (2 * z) + if z % 3 = 2 then F' h 1 ((2 * z - 1) / 3) else 0 := by
    rw [F'_succ h 2 z hz]
    simp only [show 1 ≤ 2 by decide, true_and]
  have hF2b : F' h 2 z = F' (h - 1) 2 (2 * z) + if z % 3 = 2 then F' (h - 1) 1 ((2 * z - 1) / 3) else 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
    simp only [Nat.add_sub_cancel]
    rw [F'_succ m 2 z hz]
    simp only [show 1 ≤ 2 by decide, true_and]
  have hF1b : F' h 1 z = F' (h - 1) 1 (2 * z) + if z % 3 = 2 then 1 else 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
    simp only [Nat.add_sub_cancel]
    rw [F'_succ m 1 z hz]
    simp only [le_refl, true_and, Nat.sub_self]
    by_cases h2 : z % 3 = 2
    · simp only [h2, ↓reduceIte]
      rw [F'_zero_k m _ (by omega)]
    · simp only [h2, ↓reduceIte]
  rw [hF2a, hF2b, hF1b]
  by_cases h2 : z % 3 = 2
  · simp only [h2, ↓reduceIte]
    have hE1 : E' 1 h ((2 * z - 1) / 3) =
        2 * (if (2 ^ h * ((2 * z - 1) / 3)) % 3 = 1 then 1 else 0) - 1 :=
      E'_one_formula h ((2 * z - 1) / 3) hh (by omega)
    unfold E' a' at hE1
    simp only [show (1 : ℕ) ≠ 0 by decide, Nat.sub_self, ↓reduceIte, hq1] at hE1
    push_cast at hE1 ⊢
    linarith
  · simp only [h2, ↓reduceIte]
    push_cast
    ring

private lemma E'_step_ge3 (j h z : ℕ) (hj : 3 ≤ j) (hh : 1 ≤ h) (hz : 1 ≤ z) :
    E' j (h + 1) z =
      E' j h (2 * z) +
        if z % 3 = 2 then 3 * E' (j - 1) h ((2 * z - 1) / 3) else 0 := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : j - 1 ≠ 0 := by omega
  have hj2 : j - 2 ≠ 0 := by omega
  have hqj : q' j = 3 * q' (j - 1) := by
    unfold q'
    have : j - 1 = (j - 2) + 1 := by omega
    rw [show j - 1 - 1 = j - 2 by omega, this, pow_succ]
    ring
  have hqj1 : q' (j - 1) = 3 * q' (j - 2) := by
    unfold q'
    have : j - 1 - 1 = (j - 2 - 1) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hrec : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      F' n k z = F' (n - 1) k (2 * z) + if z % 3 = 2 then F' (n - 1) (k - 1) ((2 * z - 1) / 3) else 0 := by
    intro n k hn hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    rw [F'_succ m k z hz]
    simp only [hk, true_and]
  unfold E' a'
  simp only [hj0, hj1, hj2, show j - 1 - 1 = j - 2 by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [hrec (h + 1) j (by omega) (by omega), hrec h j hh (by omega), hrec h (j - 1) hh (by omega)]
  simp only [Nat.add_sub_cancel]
  by_cases h2 : z % 3 = 2
  · simp only [h2, ↓reduceIte]
    rw [hqj, hqj1, show j - 1 - 1 = j - 2 by omega]
    push_cast
    ring
  · simp only [h2, ↓reduceIte]
    push_cast
    ring

private lemma E'_one_h (j z : ℕ) (hj : 2 ≤ j) (hz : 1 ≤ z) : E' j 1 z = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : j - 1 ≠ 0 := by omega
  unfold E' a'
  simp only [hj0, hj1, Nat.sub_self, ↓reduceIte]
  rw [F'_gt 1 j z hz (by omega), F'_gt 0 j z hz (by omega), F'_gt 0 (j - 1) z hz (by omega)]
  simp

private lemma E'_sum_two (h z : ℕ) (hh : 1 ≤ h) (hz : 1 ≤ z) :
    E' 2 h z =
      ∑ b ∈ Finset.Ico 1 h,
        if (2 ^ b * z) % 3 = 1 then
          6 * (if (2 ^ (h - b) * ((2 ^ b * z - 1) / 3)) % 3 = 1 then 1 else 0) - 2
        else 0 := by
  induction h generalizing z with
  | zero => omega
  | succ h ih =>
    by_cases hh0 : h = 0
    · subst hh0
      simp only [zero_add, Finset.Ico_self, Finset.sum_empty]
      exact E'_one_h 2 z (by decide) hz
    · have hh1 : 1 ≤ h := by omega
      rw [E'_step_two h z hh1 hz, ih (2 * z) hh1 (by omega)]
      have hsplit : Finset.Ico 1 (h + 1) = insert 1 (Finset.Ico 2 (h + 1)) := by
        ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h1not : (1 : ℕ) ∉ Finset.Ico 2 (h + 1) := by simp only [Finset.mem_Ico]; omega
      conv_rhs => rw [hsplit, Finset.sum_insert h1not, add_comm]
      congr 1
      · refine Finset.sum_bij (fun b _ => b + 1) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Ico] at hb ⊢; omega
        · intro _ _ _ _ hab; omega
        · intro c hc; simp only [Finset.mem_Ico] at hc
          exact ⟨c - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro b _
          rw [show 2 ^ (b + 1) * z = 2 ^ b * (2 * z) by ring, show h + 1 - (b + 1) = h - b by omega]
      · have h2m : (2 ^ 1 * z) % 3 = 1 ↔ z % 3 = 2 := by rw [pow_one]; omega
        rw [Nat.add_sub_cancel]
        by_cases h2 : z % 3 = 2
        · simp only [h2, h2m.mpr h2, ↓reduceIte]; rw [pow_one]
        · have h2' : ¬((2 ^ 1 * z) % 3 = 1) := fun hx => h2 (h2m.mp hx)
          simp only [h2, h2', ↓reduceIte]

private lemma E'_sum_ge3 (j h z : ℕ) (hj : 3 ≤ j) (hh : 1 ≤ h) (hz : 1 ≤ z) :
    E' j h z =
      ∑ b ∈ Finset.Ico 1 h,
        if (2 ^ b * z) % 3 = 1 then
          3 * E' (j - 1) (h - b) ((2 ^ b * z - 1) / 3)
        else 0 := by
  induction h generalizing z with
  | zero => omega
  | succ h ih =>
    by_cases hh0 : h = 0
    · subst hh0
      simp only [zero_add, Finset.Ico_self, Finset.sum_empty]
      exact E'_one_h j z (by omega) hz
    · have hh1 : 1 ≤ h := by omega
      rw [E'_step_ge3 j h z hj hh1 hz, ih (2 * z) hh1 (by omega)]
      have hsplit : Finset.Ico 1 (h + 1) = insert 1 (Finset.Ico 2 (h + 1)) := by
        ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h1not : (1 : ℕ) ∉ Finset.Ico 2 (h + 1) := by simp only [Finset.mem_Ico]; omega
      conv_rhs => rw [hsplit, Finset.sum_insert h1not, add_comm]
      congr 1
      · refine Finset.sum_bij (fun b _ => b + 1) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Ico] at hb ⊢; omega
        · intro _ _ _ _ hab; omega
        · intro c hc; simp only [Finset.mem_Ico] at hc
          exact ⟨c - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro b _
          rw [show 2 ^ (b + 1) * z = 2 ^ b * (2 * z) by ring, show h + 1 - (b + 1) = h - b by omega]
      · have h2m : (2 ^ 1 * z) % 3 = 1 ↔ z % 3 = 2 := by rw [pow_one]; omega
        rw [Nat.add_sub_cancel]
        by_cases h2 : z % 3 = 2
        · simp only [h2, h2m.mpr h2, ↓reduceIte]; rw [pow_one]
        · have h2' : ¬((2 ^ 1 * z) % 3 = 1) := fun hx => h2 (h2m.mp hx)
          simp only [h2, h2', ↓reduceIte]

private lemma E'_div3_zero (j h z : ℕ) (hj : 2 ≤ j) (hh : 1 ≤ h) (hz : 1 ≤ z) (h3 : z % 3 = 0) :
    E' j h z = 0 := by
  by_cases hj2 : j = 2
  · subst hj2
    rw [E'_sum_two h z hh hz]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hn : (2 ^ b * z) % 3 ≠ 1 := by
      have := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h3) (2 ^ b))
      omega
    simp only [hn, ↓reduceIte]
  · rw [E'_sum_ge3 j h z (by omega) hh hz]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hn : (2 ^ b * z) % 3 ≠ 1 := by
      have := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h3) (2 ^ b))
      omega
    simp only [hn, ↓reduceIte]

private lemma mod_div3_eq (a b m : ℕ) (hm : 1 ≤ m) (hmod : a % 3 ^ (m + 1) = b % 3 ^ (m + 1))
    (ha : a % 3 = 1) : ((a - 1) / 3) % 3 ^ m = ((b - 1) / 3) % 3 ^ m := by
  have hdvd3 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
  have h3ab : a % 3 = b % 3 := by
    calc a % 3 = (a % 3 ^ (m + 1)) % 3 := (Nat.mod_mod_of_dvd a hdvd3).symm
      _ = (b % 3 ^ (m + 1)) % 3 := by rw [hmod]
      _ = b % 3 := Nat.mod_mod_of_dvd b hdvd3
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  have h1a : 1 ≤ a := by omega
  have h1b : 1 ≤ b := by omega
  by_cases hle : b ≤ a
  · obtain ⟨c, hc⟩ := dvd_sub_of_mod_eq a b (3 ^ (m + 1)) hle hmod
    have hc3 : a - b = 3 * (3 ^ m * c) := by rw [hc, hpow]; ring
    have heq : (a - 1) / 3 = (b - 1) / 3 + 3 ^ m * c := by omega
    rw [heq, Nat.add_mul_mod_self_left]
  · have hle' : a ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    obtain ⟨c, hc⟩ := dvd_sub_of_mod_eq b a (3 ^ (m + 1)) hle' hmod.symm
    have hc3 : b - a = 3 * (3 ^ m * c) := by rw [hc, hpow]; ring
    have heq : (b - 1) / 3 = (a - 1) / 3 + 3 ^ m * c := by omega
    rw [heq, Nat.add_mul_mod_self_left]

private lemma E'_mod_eq (j h z₁ z₂ : ℕ) (hj : 1 ≤ j) (hh : 1 ≤ h) (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂)
    (hm : z₁ % 3 ^ j = z₂ % 3 ^ j) : E' j h z₁ = E' j h z₂ := by
  induction j generalizing h z₁ z₂ with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      rw [E'_one_formula h z₁ hh hz₁, E'_one_formula h z₂ hh hz₂]
      simp only [zero_add, pow_one] at hm
      rw [show (2 ^ h * z₁) % 3 = (2 ^ h * z₂) % 3 by rw [Nat.mul_mod, hm, ← Nat.mul_mod]]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [E'_sum_two h z₁ hh hz₁, E'_sum_two h z₂ hh hz₂]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hmul9 : (2 ^ b * z₁) % 9 = (2 ^ b * z₂) % 9 := by
          rw [Nat.mul_mod, show (9 : ℕ) = 3 ^ (1 + 1) by decide, hm, ← Nat.mul_mod]
        have hmul3 : (2 ^ b * z₁) % 3 = (2 ^ b * z₂) % 3 := by omega
        by_cases h1 : (2 ^ b * z₁) % 3 = 1
        · have h2 : (2 ^ b * z₂) % 3 = 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          have hd : ((2 ^ b * z₁ - 1) / 3) % 3 = ((2 ^ b * z₂ - 1) / 3) % 3 := by
            have := mod_div3_eq (2 ^ b * z₁) (2 ^ b * z₂) 1 le_rfl hmul9 h1
            simpa only [pow_one] using this
          rw [show (2 ^ (h - b) * ((2 ^ b * z₁ - 1) / 3)) % 3 =
              (2 ^ (h - b) * ((2 ^ b * z₂ - 1) / 3)) % 3 by rw [Nat.mul_mod, hd, ← Nat.mul_mod]]
        · have h2 : ¬((2 ^ b * z₂) % 3 = 1) := by omega
          simp only [h1, h2, ↓reduceIte]
      · have hjge3 : 3 ≤ j + 1 := by omega
        rw [E'_sum_ge3 (j + 1) h z₁ hjge3 hh hz₁, E'_sum_ge3 (j + 1) h z₂ hjge3 hh hz₂]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbh : 1 ≤ h - b := by simp only [Finset.mem_Ico] at hb; omega
        have hmulj : (2 ^ b * z₁) % 3 ^ (j + 1) = (2 ^ b * z₂) % 3 ^ (j + 1) := by
          rw [Nat.mul_mod, hm, ← Nat.mul_mod]
        have h3d : 3 ∣ 3 ^ (j + 1) := dvd_pow_self 3 (by omega)
        have hmul3 : (2 ^ b * z₁) % 3 = (2 ^ b * z₂) % 3 := by
          calc (2 ^ b * z₁) % 3 = ((2 ^ b * z₁) % 3 ^ (j + 1)) % 3 := (Nat.mod_mod_of_dvd _ h3d).symm
            _ = ((2 ^ b * z₂) % 3 ^ (j + 1)) % 3 := by rw [hmulj]
            _ = (2 ^ b * z₂) % 3 := Nat.mod_mod_of_dvd _ h3d
        by_cases h1 : (2 ^ b * z₁) % 3 = 1
        · have h2 : (2 ^ b * z₂) % 3 = 1 := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
          have hd := mod_div3_eq (2 ^ b * z₁) (2 ^ b * z₂) j (by omega) hmulj h1
          have h2b : 2 ≤ 2 ^ b := two_le_pow2 b (Finset.mem_Ico.mp hb).1
          have hw1 : 1 ≤ (2 ^ b * z₁ - 1) / 3 := by
            have : 2 ≤ 2 ^ b * z₁ := le_trans h2b (Nat.le_mul_of_pos_right _ hz₁); omega
          have hw2 : 1 ≤ (2 ^ b * z₂ - 1) / 3 := by
            have : 2 ≤ 2 ^ b * z₂ := le_trans h2b (Nat.le_mul_of_pos_right _ hz₂); omega
          rw [ih (h - b) _ _ (by omega) hbh hw1 hw2 hd]
        · have h2 : ¬((2 ^ b * z₂) % 3 = 1) := by omega
          simp only [h1, h2, ↓reduceIte]

private lemma sum_range3_perm (f : ℕ → ℤ) (c : ℕ) (hc : c % 3 ≠ 0)
    (hmod : ∀ t₁ t₂ : ℕ, t₁ % 3 = t₂ % 3 → f t₁ = f t₂) :
    ∑ t ∈ Finset.range 3, f (t * c) = ∑ t ∈ Finset.range 3, f t := by
  have hr : ∀ g : ℕ → ℤ, ∑ t ∈ Finset.range 3, g t = g 0 + g 1 + g 2 := by
    intro g
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hr, hr]
  by_cases hc1 : c % 3 = 1
  · rw [hmod (0 * c) 0 (by omega), hmod (1 * c) 1 (by omega), hmod (2 * c) 2 (by omega)]
  · have hc2 : c % 3 = 2 := by omega
    rw [hmod (0 * c) 0 (by omega), hmod (1 * c) 2 (by omega), hmod (2 * c) 1 (by omega)]
    ring

private lemma pow2_not_dvd3 (k : ℕ) : (2 ^ k) % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private lemma E'_lift_zero (j h z : ℕ) (hj : 2 ≤ j) (hh : 1 ≤ h) (hz : 1 ≤ z) :
    ∑ t ∈ Finset.range 3, E' j h (z + t * 3 ^ (j - 1)) = 0 := by
  induction j generalizing h z with
  | zero => omega
  | succ j ih =>
    by_cases hj1 : j = 1
    · subst hj1
      have hsub : ∀ t ∈ Finset.range 3,
          E' 2 h (z + t * 3) =
            ∑ b ∈ Finset.Ico 1 h,
              if (2 ^ b * (z + t * 3)) % 3 = 1 then
                6 * (if (2 ^ (h - b) * ((2 ^ b * (z + t * 3) - 1) / 3)) % 3 = 1 then 1 else 0) - 2
              else 0 := fun t _ => E'_sum_two h (z + t * 3) hh (by omega)
      simp only [show 1 + 1 - 1 = 1 by decide, pow_one]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hm : ∀ t : ℕ, (2 ^ b * (z + t * 3)) % 3 = (2 ^ b * z) % 3 := by
        intro t
        have : 2 ^ b * (z + t * 3) = 2 ^ b * z + 3 * (2 ^ b * t) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      by_cases h1 : (2 ^ b * z) % 3 = 1
      · set r0 := (2 ^ (h - b) * ((2 ^ b * z - 1) / 3)) % 3
        set c0 := (2 ^ (h - b) * 2 ^ b) % 3
        have hc0 : c0 % 3 ≠ 0 := by
          have : c0 = 2 ^ (h - b + b) % 3 := by simp only [c0, ← pow_add]
          rw [this, Nat.mod_mod]
          exact pow2_not_dvd3 _
        have hrew : ∀ t ∈ Finset.range 3,
            (if (2 ^ b * (z + t * 3)) % 3 = 1 then
              6 * (if (2 ^ (h - b) * ((2 ^ b * (z + t * 3) - 1) / 3)) % 3 = 1 then 1 else 0) - 2
            else 0) =
              (6 : ℤ) * (if (r0 + t * c0) % 3 = 1 then 1 else 0) - 2 := by
          intro t _
          have ht1 : (2 ^ b * (z + t * 3)) % 3 = 1 := by rw [hm]; exact h1
          simp only [ht1, ↓reduceIte]
          have hdiv : (2 ^ b * (z + t * 3) - 1) / 3 = (2 ^ b * z - 1) / 3 + t * 2 ^ b := by
            have hpos : 1 ≤ 2 ^ b * z := Nat.mul_pos (Nat.two_pow_pos b) hz
            have heq : 2 ^ b * (z + t * 3) - 1 = (2 ^ b * z - 1) + 3 * (t * 2 ^ b) := by
              have : 2 ^ b * (z + t * 3) = 2 ^ b * z + 3 * (t * 2 ^ b) := by ring
              omega
            rw [heq, Nat.add_mul_div_left _ _ (by decide)]
          have hmod_eq : (2 ^ (h - b) * ((2 ^ b * (z + t * 3) - 1) / 3)) % 3 = (r0 + t * c0) % 3 := by
            rw [hdiv, show 2 ^ (h - b) * ((2 ^ b * z - 1) / 3 + t * 2 ^ b) =
                2 ^ (h - b) * ((2 ^ b * z - 1) / 3) + t * (2 ^ (h - b) * 2 ^ b) by ring]
            rw [Nat.add_mod, Nat.mul_mod t (2 ^ (h - b) * 2 ^ b), Nat.add_mod r0 (t * c0), Nat.mul_mod t c0]
            simp only [r0, c0, Nat.mod_mod]
          rw [hmod_eq]
        rw [Finset.sum_congr rfl hrew]
        rw [sum_range3_perm
          (fun u => (6 : ℤ) * (if (r0 + u) % 3 = 1 then 1 else 0) - 2) c0 hc0
          (fun t₁ t₂ ht => by simp only [show (r0 + t₁) % 3 = (r0 + t₂) % 3 by omega])]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        have hr0 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 := by omega
        rcases hr0 with h' | h' | h'
        · rw [h']; decide
        · rw [h']; decide
        · rw [h']; decide
      · refine Finset.sum_eq_zero fun t _ => ?_
        have ht1 : ¬((2 ^ b * (z + t * 3)) % 3 = 1) := by rw [hm]; exact h1
        simp only [ht1, ↓reduceIte]
    · have hjge3 : 3 ≤ j + 1 := by omega
      have hsub : ∀ t ∈ Finset.range 3,
          E' (j + 1) h (z + t * 3 ^ j) =
            ∑ b ∈ Finset.Ico 1 h,
              if (2 ^ b * (z + t * 3 ^ j)) % 3 = 1 then
                3 * E' j (h - b) ((2 ^ b * (z + t * 3 ^ j) - 1) / 3)
              else 0 := fun t _ => by
        simpa only [Nat.add_sub_cancel] using E'_sum_ge3 (j + 1) h (z + t * 3 ^ j) hjge3 hh (by omega)
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbh : 1 ≤ h - b := by simp only [Finset.mem_Ico] at hb; omega
      have hm : ∀ t : ℕ, (2 ^ b * (z + t * 3 ^ j)) % 3 = (2 ^ b * z) % 3 := by
        intro t
        have hd : 3 ∣ 2 ^ b * (t * 3 ^ j) :=
          Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) t) _
        have he : 2 ^ b * (z + t * 3 ^ j) = 2 ^ b * z + 2 ^ b * (t * 3 ^ j) := by ring
        rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      by_cases h1 : (2 ^ b * z) % 3 = 1
      · set w0 := (2 ^ b * z - 1) / 3
        have hw0 : 1 ≤ w0 := by
          have h2b : 2 ≤ 2 ^ b := two_le_pow2 b (Finset.mem_Ico.mp hb).1
          have : 2 ≤ 2 ^ b * z := le_trans h2b (Nat.le_mul_of_pos_right _ hz); omega
        have hrew : ∀ t ∈ Finset.range 3,
            (if (2 ^ b * (z + t * 3 ^ j)) % 3 = 1 then
              3 * E' j (h - b) ((2 ^ b * (z + t * 3 ^ j) - 1) / 3)
            else 0) =
              3 * E' j (h - b) (w0 + (t * 2 ^ b) * 3 ^ (j - 1)) := by
          intro t _
          have ht1 : (2 ^ b * (z + t * 3 ^ j)) % 3 = 1 := by rw [hm]; exact h1
          simp only [ht1, ↓reduceIte]
          have hdiv : (2 ^ b * (z + t * 3 ^ j) - 1) / 3 = w0 + (t * 2 ^ b) * 3 ^ (j - 1) := by
            have hpos : 1 ≤ 2 ^ b * z := Nat.mul_pos (Nat.two_pow_pos b) hz
            have hpow : 3 ^ j = 3 * 3 ^ (j - 1) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
              ring
            have heq : 2 ^ b * (z + t * 3 ^ j) - 1 = (2 ^ b * z - 1) + 3 * ((t * 2 ^ b) * 3 ^ (j - 1)) := by
              have : 2 ^ b * (z + t * 3 ^ j) = 2 ^ b * z + 3 * ((t * 2 ^ b) * 3 ^ (j - 1)) := by
                rw [hpow]; ring
              omega
            rw [heq, Nat.add_mul_div_left _ _ (by decide)]
          rw [hdiv]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        have hmod_fn : ∀ u₁ u₂ : ℕ, u₁ % 3 = u₂ % 3 →
            E' j (h - b) (w0 + u₁ * 3 ^ (j - 1)) = E' j (h - b) (w0 + u₂ * 3 ^ (j - 1)) := by
          intro u₁ u₂ hu
          refine E'_mod_eq j (h - b) _ _ (by omega) hbh (by omega) (by omega) ?_
          have hpow : 3 ^ j = 3 * 3 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
            ring
          have hmul : (u₁ * 3 ^ (j - 1)) % 3 ^ j = (u₂ * 3 ^ (j - 1)) % 3 ^ j := by
            rw [hpow, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hu]
          rw [Nat.add_mod, hmul, ← Nat.add_mod]
        rw [sum_range3_perm (fun u => E' j (h - b) (w0 + u * 3 ^ (j - 1))) (2 ^ b)
              (pow2_not_dvd3 b) hmod_fn,
            ih (h - b) w0 (by omega) hbh hw0, mul_zero]
      · refine Finset.sum_eq_zero fun t _ => ?_
        have ht1 : ¬((2 ^ b * (z + t * 3 ^ j)) % 3 = 1) := by rw [hm]; exact h1
        simp only [ht1, ↓reduceIte]

private lemma lte_pow2_q (j : ℕ) (hj : 1 ≤ j) :
    ∃ u : ℕ, u % 3 ≠ 0 ∧ 2 ^ (q' j) = 1 + 3 ^ j * u := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      exact ⟨1, by decide, by decide⟩
    · obtain ⟨u, hu, heq⟩ := ih (by omega)
      have hq : q' (j + 1) = 3 * q' j := by
        unfold q'
        rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
        ring
      refine ⟨u + 3 ^ j * u ^ 2 + 3 ^ (2 * j - 1) * u ^ 3, ?_, ?_⟩
      · have h1 : 3 ∣ 3 ^ j * u ^ 2 := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
        have h2 : 3 ∣ 3 ^ (2 * j - 1) * u ^ 3 := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
        have h3 : (u + 3 ^ j * u ^ 2 + 3 ^ (2 * j - 1) * u ^ 3) % 3 = u % 3 := by
          rw [add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_add h1 h2), add_zero, Nat.mod_mod]
        rw [h3]
        exact hu
      · rw [hq, mul_comm 3, pow_mul, heq]
        have hp1 : 3 ^ (j + 1) * (3 ^ j * u ^ 2) = 3 * (3 ^ j * u) ^ 2 := by
          rw [pow_succ]; ring
        have hp2 : 3 ^ (j + 1) * (3 ^ (2 * j - 1) * u ^ 3) = (3 ^ j * u) ^ 3 := by
          have : 3 ^ (j + 1) * 3 ^ (2 * j - 1) = 3 ^ (3 * j) := by
            rw [← pow_add]; congr 1; omega
          calc 3 ^ (j + 1) * (3 ^ (2 * j - 1) * u ^ 3)
              = (3 ^ (j + 1) * 3 ^ (2 * j - 1)) * u ^ 3 := by ring
            _ = 3 ^ (3 * j) * u ^ 3 := by rw [this]
            _ = (3 ^ j * u) ^ 3 := by rw [mul_pow, ← pow_mul]; congr 2; ring
        have hp0 : 3 ^ (j + 1) * u = 3 * (3 ^ j * u) := by rw [pow_succ]; ring
        linarith

private lemma pow_q_mul_mod_u (j u t : ℕ) (hj : 1 ≤ j) (heq : 2 ^ (q' j) = 1 + 3 ^ j * u) :
    2 ^ (t * q' j) % 3 ^ (j + 1) = (1 + t * u * 3 ^ j) % 3 ^ (j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_mul, one_mul, pow_add, Nat.mul_mod, ih, heq, ← Nat.mul_mod]
    have hmul : (1 + t * u * 3 ^ j) * (1 + 3 ^ j * u) =
        (1 + (t + 1) * u * 3 ^ j) + 3 ^ (j + 1) * (t * u ^ 2 * 3 ^ (j - 1)) := by
      have hp : 3 ^ (j + 1) * 3 ^ (j - 1) = 3 ^ j * 3 ^ j := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (1 + t * u * 3 ^ j) * (1 + 3 ^ j * u)
          = (1 + (t + 1) * u * 3 ^ j) + (3 ^ j * 3 ^ j) * (t * u ^ 2) := by ring
        _ = (1 + (t + 1) * u * 3 ^ j) + (3 ^ (j + 1) * 3 ^ (j - 1)) * (t * u ^ 2) := by rw [hp]
        _ = (1 + (t + 1) * u * 3 ^ j) + 3 ^ (j + 1) * (t * u ^ 2 * 3 ^ (j - 1)) := by ring
    rw [hmul, Nat.add_mul_mod_self_left]

private lemma E'_period (j h z : ℕ) (hj : 1 ≤ j) (hh : 1 ≤ h) (hz : 1 ≤ z) :
    E' j (h + q' j) z = E' j h z := by
  induction j generalizing h z with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      rw [E'_one_formula (h + q' 1) z (by omega) hz, E'_one_formula h z hh hz]
      have : (2 ^ (h + q' 1) * z) % 3 = (2 ^ h * z) % 3 := by
        rw [show q' 1 = 2 by decide, pow_add, show 2 ^ h * 2 ^ 2 * z = 4 * (2 ^ h * z) by ring,
          Nat.mul_mod, show 4 % 3 = 1 by decide, one_mul, Nat.mod_mod]
      rw [this]
    · by_cases hj1 : j = 1
      · subst hj1
        have hq2 : q' 2 = 6 := by decide
        rw [hq2, E'_sum_two (h + 6) z (by omega) hz, E'_sum_two h z hh hz]
        have hunion : Finset.Ico 1 (h + 6) = Finset.Ico 1 h ∪ Finset.Ico h (h + 6) := by
          ext b; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ico 1 h) (Finset.Ico h (h + 6)) := by
          rw [Finset.disjoint_left]; intro b hb1 hb2
          simp only [Finset.mem_Ico] at hb1 hb2; omega
        rw [hunion, Finset.sum_union hdisj]
        have hhead :
            ∑ b ∈ Finset.Ico 1 h,
              (if (2 ^ b * z) % 3 = 1 then
                (6 : ℤ) * (if (2 ^ (h + 6 - b) * ((2 ^ b * z - 1) / 3)) % 3 = 1 then 1 else 0) - 2
              else 0) =
            ∑ b ∈ Finset.Ico 1 h,
              (if (2 ^ b * z) % 3 = 1 then
                (6 : ℤ) * (if (2 ^ (h - b) * ((2 ^ b * z - 1) / 3)) % 3 = 1 then 1 else 0) - 2
              else 0) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbh : b < h := (Finset.mem_Ico.mp hb).2
          have hm : (2 ^ (h + 6 - b) * ((2 ^ b * z - 1) / 3)) % 3 =
              (2 ^ (h - b) * ((2 ^ b * z - 1) / 3)) % 3 := by
            rw [show h + 6 - b = (h - b) + 6 by omega, pow_add,
              show 2 ^ (h - b) * 2 ^ 6 * ((2 ^ b * z - 1) / 3) =
                64 * (2 ^ (h - b) * ((2 ^ b * z - 1) / 3)) by ring,
              Nat.mul_mod, show 64 % 3 = 1 by decide, one_mul, Nat.mod_mod]
          rw [hm]
        have htail :
            ∑ b ∈ Finset.Ico h (h + 6),
              (if (2 ^ b * z) % 3 = 1 then
                (6 : ℤ) * (if (2 ^ (h + 6 - b) * ((2 ^ b * z - 1) / 3)) % 3 = 1 then 1 else 0) - 2
              else 0) = 0 := by
          have hbij :
              ∑ b ∈ Finset.Ico h (h + 6),
                (if (2 ^ b * z) % 3 = 1 then
                  (6 : ℤ) * (if (2 ^ (h + 6 - b) * ((2 ^ b * z - 1) / 3)) % 3 = 1 then 1 else 0) - 2
                else 0) =
              ∑ d ∈ Finset.range 6,
                (if (2 ^ d * (2 ^ h * z)) % 3 = 1 then
                  (6 : ℤ) * (if (2 ^ (6 - d) * ((2 ^ d * (2 ^ h * z) - 1) / 3)) % 3 = 1 then 1 else 0) - 2
                else 0) := by
            refine Finset.sum_bij (fun b _ => b - h) ?_ ?_ ?_ ?_
            · intro b hb; simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
            · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
            · intro d hd; simp only [Finset.mem_range] at hd
              exact ⟨h + d, by simp only [Finset.mem_Ico]; omega, by omega⟩
            · intro b hb
              simp only [Finset.mem_Ico] at hb
              have h1 : 2 ^ (b - h) * (2 ^ h * z) = 2 ^ b * z := by
                rw [← mul_assoc, ← pow_add, show b - h + h = b by omega]
              have h2 : 6 - (b - h) = h + 6 - b := by omega
              rw [h1, h2]
          rw [hbij]
          set v := 2 ^ h * z
          have hv_pos : 1 ≤ v := Nat.mul_pos (Nat.two_pow_pos h) hz
          have hstep : ∀ d : ℕ, d < 6 →
              (if (2 ^ d * v) % 3 = 1 then
                (6 : ℤ) * (if (2 ^ (6 - d) * ((2 ^ d * v - 1) / 3)) % 3 = 1 then 1 else 0) - 2
              else 0) =
              (if (2 ^ d * (v % 9)) % 3 = 1 then
                (6 : ℤ) * (if (2 ^ (6 - d) * ((2 ^ d * (v % 9) - 1) / 3)) % 3 = 1 then 1 else 0) - 2
              else 0) := by
            intro d _
            have hm9 : (2 ^ d * v) % 9 = (2 ^ d * (v % 9)) % 9 := by
              rw [Nat.mul_mod (2 ^ d) v, Nat.mul_mod (2 ^ d) (v % 9), Nat.mod_mod]
            have hm3 : (2 ^ d * v) % 3 = (2 ^ d * (v % 9)) % 3 := by omega
            by_cases h1 : (2 ^ d * v) % 3 = 1
            · have h2 : (2 ^ d * (v % 9)) % 3 = 1 := by omega
              simp only [h1, h2, ↓reduceIte]
              have hdm := mod_div3_eq (2 ^ d * v) (2 ^ d * (v % 9)) 1 le_rfl
                (by simpa only [show (3 : ℕ) ^ (1 + 1) = 9 by decide] using hm9) h1
              simp only [pow_one] at hdm
              rw [show (2 ^ (6 - d) * ((2 ^ d * v - 1) / 3)) % 3 =
                  (2 ^ (6 - d) * ((2 ^ d * (v % 9) - 1) / 3)) % 3 by rw [Nat.mul_mod, hdm, ← Nat.mul_mod]]
            · have h2 : ¬((2 ^ d * (v % 9)) % 3 = 1) := by omega
              simp only [h1, h2, ↓reduceIte]
          have hcongr :
              ∑ d ∈ Finset.range 6,
                (if (2 ^ d * v) % 3 = 1 then
                  (6 : ℤ) * (if (2 ^ (6 - d) * ((2 ^ d * v - 1) / 3)) % 3 = 1 then 1 else 0) - 2
                else 0) =
              ∑ d ∈ Finset.range 6,
                (if (2 ^ d * (v % 9)) % 3 = 1 then
                  (6 : ℤ) * (if (2 ^ (6 - d) * ((2 ^ d * (v % 9) - 1) / 3)) % 3 = 1 then 1 else 0) - 2
                else 0) :=
            Finset.sum_congr rfl fun d hd => hstep d (Finset.mem_range.mp hd)
          refine hcongr.trans ?_
          have hv9 : v % 9 = 0 ∨ v % 9 = 1 ∨ v % 9 = 2 ∨ v % 9 = 3 ∨ v % 9 = 4 ∨
              v % 9 = 5 ∨ v % 9 = 6 ∨ v % 9 = 7 ∨ v % 9 = 8 := by omega
          rcases hv9 with h' | h' | h' | h' | h' | h' | h' | h' | h'
          · rw [h']; decide
          · rw [h']; decide
          · rw [h']; decide
          · rw [h']; decide
          · rw [h']; decide
          · rw [h']; decide
          · rw [h']; decide
          · rw [h']; decide
          · rw [h']; decide
        exact (congrArg₂ (· + ·) hhead htail).trans (Int.add_zero _)
      · have hjge3 : 3 ≤ j + 1 := by omega
        have hqeq : q' (j + 1) = 3 * q' j := by
          unfold q'
          rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
          ring
        rw [E'_sum_ge3 (j + 1) (h + q' (j + 1)) z hjge3 (by omega) hz,
            E'_sum_ge3 (j + 1) h z hjge3 hh hz]
        simp only [Nat.add_sub_cancel]
        have hunion : Finset.Ico 1 (h + q' (j + 1)) =
            Finset.Ico 1 h ∪ Finset.Ico h (h + q' (j + 1)) := by
          ext b; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ico 1 h) (Finset.Ico h (h + q' (j + 1))) := by
          rw [Finset.disjoint_left]; intro b hb1 hb2
          simp only [Finset.mem_Ico] at hb1 hb2; omega
        rw [hunion, Finset.sum_union hdisj]
        have hhead :
            ∑ b ∈ Finset.Ico 1 h,
              (if (2 ^ b * z) % 3 = 1 then
                3 * E' j (h + q' (j + 1) - b) ((2 ^ b * z - 1) / 3)
              else 0) =
            ∑ b ∈ Finset.Ico 1 h,
              (if (2 ^ b * z) % 3 = 1 then
                3 * E' j (h - b) ((2 ^ b * z - 1) / 3)
              else 0) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbh : b < h := (Finset.mem_Ico.mp hb).2
          by_cases h1 : (2 ^ b * z) % 3 = 1
          · simp only [h1, ↓reduceIte]
            have h2b : 2 ≤ 2 ^ b := two_le_pow2 b (Finset.mem_Ico.mp hb).1
            have hw : 1 ≤ (2 ^ b * z - 1) / 3 := by
              have : 2 ≤ 2 ^ b * z := le_trans h2b (Nat.le_mul_of_pos_right _ hz); omega
            have hstep : ∀ k : ℕ, E' j (h - b + k * q' j) ((2 ^ b * z - 1) / 3) =
                E' j (h - b) ((2 ^ b * z - 1) / 3) := by
              intro k
              induction k with
              | zero => simp
              | succ k ihk =>
                rw [Nat.add_mul, one_mul, ← add_assoc, ih _ _ (by omega) (by omega) hw, ihk]
            rw [show h + q' (j + 1) - b = h - b + 3 * q' j by rw [hqeq]; omega, hstep 3]
          · simp only [h1, ↓reduceIte]
        have htail :
            ∑ b ∈ Finset.Ico h (h + q' (j + 1)),
              (if (2 ^ b * z) % 3 = 1 then
                3 * E' j (h + q' (j + 1) - b) ((2 ^ b * z - 1) / 3)
              else 0) = 0 := by
          set Q := q' j
          have hQpos : 1 ≤ Q := by
            unfold Q q'
            exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
          have hbij :
              ∑ b ∈ Finset.Ico h (h + 3 * Q),
                (if (2 ^ b * z) % 3 = 1 then
                  3 * E' j (h + 3 * Q - b) ((2 ^ b * z - 1) / 3)
                else 0) =
              ∑ r ∈ Finset.range Q,
                ∑ t ∈ Finset.range 3,
                  (if (2 ^ (h + r + t * Q) * z) % 3 = 1 then
                    3 * E' j (3 * Q - (r + t * Q)) ((2 ^ (h + r + t * Q) * z - 1) / 3)
                  else 0) := by
            rw [Finset.sum_comm]
            have hpair :
                ∑ p ∈ Finset.range 3 ×ˢ Finset.range Q,
                  (if (2 ^ (h + p.2 + p.1 * Q) * z) % 3 = 1 then
                    3 * E' j (3 * Q - (p.2 + p.1 * Q)) ((2 ^ (h + p.2 + p.1 * Q) * z - 1) / 3)
                  else 0) =
                ∑ t ∈ Finset.range 3,
                  ∑ r ∈ Finset.range Q,
                    (if (2 ^ (h + r + t * Q) * z) % 3 = 1 then
                      3 * E' j (3 * Q - (r + t * Q)) ((2 ^ (h + r + t * Q) * z - 1) / 3)
                    else 0) :=
              Finset.sum_product _ _ _
            rw [← hpair]
            symm
            refine Finset.sum_bij (fun p _ => h + p.2 + p.1 * Q) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_product, Finset.mem_range] at hp
              simp only [Finset.mem_Ico]
              exact ⟨by omega, by nlinarith⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              rcases p₁ with ⟨t₁, r₁⟩
              rcases p₂ with ⟨t₂, r₂⟩
              simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
              dsimp only at heq
              have ht_eq : t₁ = t₂ := by
                by_contra hne
                have hlt : t₁ < t₂ ∨ t₂ < t₁ := Nat.lt_or_gt_of_ne hne
                rcases hlt with h1 | h1 <;> nlinarith
              subst ht_eq
              simp only [Prod.mk.injEq, true_and]
              omega
            · intro b hb
              simp only [Finset.mem_Ico] at hb
              refine ⟨((b - h) / Q, (b - h) % Q), ?_, ?_⟩
              · simp only [Finset.mem_product, Finset.mem_range]
                exact ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ (by omega)⟩
              · dsimp only
                have := Nat.div_add_mod (b - h) Q
                rw [mul_comm Q ((b - h) / Q)] at this
                omega
            · intro p hp
              simp only [Finset.mem_product, Finset.mem_range] at hp
              rw [show h + 3 * Q - (h + p.2 + p.1 * Q) = 3 * Q - (p.2 + p.1 * Q) by omega]
          rw [hqeq, hbij]
          refine Finset.sum_eq_zero fun r hr => ?_
          simp only [Finset.mem_range] at hr
          obtain ⟨u, hu, hpowu⟩ := lte_pow2_q j (by omega)
          set v := 2 ^ (h + r) * z
          have hvpos : 1 ≤ v := Nat.mul_pos (Nat.two_pow_pos _) hz
          have hmv : ∀ t : ℕ, (2 ^ (h + r + t * Q) * z) % 3 = v % 3 := by
            intro t
            have hmodt := pow_q_mul_mod_u j u t (by omega) hpowu
            have h3d : 3 ∣ 3 ^ (j + 1) := dvd_pow_self 3 (by omega)
            have h2m : 2 ^ (t * Q) % 3 = 1 := by
              calc 2 ^ (t * Q) % 3 = (2 ^ (t * Q) % 3 ^ (j + 1)) % 3 :=
                    (Nat.mod_mod_of_dvd _ h3d).symm
                _ = ((1 + t * u * 3 ^ j) % 3 ^ (j + 1)) % 3 := by rw [hmodt]
                _ = (1 + t * u * 3 ^ j) % 3 := Nat.mod_mod_of_dvd _ h3d
                _ = 1 := by
                  have hd : 3 ∣ t * u * 3 ^ j := Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
                  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
            calc (2 ^ (h + r + t * Q) * z) % 3
                = (2 ^ (t * Q) * v) % 3 := by
                    congr 1; simp only [v, pow_add]; ring
              _ = (2 ^ (t * Q) % 3 * (v % 3)) % 3 := Nat.mul_mod _ _ _
              _ = v % 3 := by rw [h2m, one_mul, Nat.mod_mod]
          by_cases hv1 : v % 3 = 1
          · set w0 := (v - 1) / 3
            have hw0 : 1 ≤ w0 := by
              have h2hr : 2 ≤ 2 ^ (h + r) := two_le_pow2 (h + r) (by omega)
              have : 2 ≤ v := le_trans h2hr (Nat.le_mul_of_pos_right _ hz)
              omega
            have hstep : ∀ k : ℕ, ∀ w : ℕ, 1 ≤ w → E' j (Q - r + k * Q) w = E' j (Q - r) w := by
              intro k w hw
              induction k with
              | zero => simp
              | succ k ihk =>
                rw [Nat.add_mul, one_mul, ← add_assoc, ih _ _ (by omega) (by omega) hw, ihk]
            have hrew : ∀ t ∈ Finset.range 3,
                (if (2 ^ (h + r + t * Q) * z) % 3 = 1 then
                  3 * E' j (3 * Q - (r + t * Q)) ((2 ^ (h + r + t * Q) * z - 1) / 3)
                else 0) =
                3 * E' j (Q - r) (w0 + (t * (u * v)) * 3 ^ (j - 1)) := by
              intro t ht
              simp only [Finset.mem_range] at ht
              have ht1 : (2 ^ (h + r + t * Q) * z) % 3 = 1 := by rw [hmv]; exact hv1
              simp only [ht1, ↓reduceIte]
              congr 1
              have htime : 3 * Q - (r + t * Q) = Q - r + (2 - t) * Q := by
                have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
                rcases ht3 with rfl | rfl | rfl <;> omega
              have hwtpos : 1 ≤ (2 ^ (h + r + t * Q) * z - 1) / 3 := by
                have h2p : 2 ≤ 2 ^ (h + r + t * Q) := two_le_pow2 (h + r + t * Q) (by omega)
                have : 2 ≤ 2 ^ (h + r + t * Q) * z := le_trans h2p (Nat.le_mul_of_pos_right _ hz)
                omega
              rw [htime, hstep (2 - t) _ hwtpos]
              refine E'_mod_eq j (Q - r) _ _ (by omega) (by omega) hwtpos (by omega) ?_
              have hmul_mod : (2 ^ (h + r + t * Q) * z) % 3 ^ (j + 1) =
                  (v + t * u * v * 3 ^ j) % 3 ^ (j + 1) := by
                have hmodt := pow_q_mul_mod_u j u t (by omega) hpowu
                rw [show 2 ^ (h + r + t * Q) * z = 2 ^ (t * Q) * v by simp only [v, pow_add]; ring]
                rw [Nat.mul_mod, hmodt, ← Nat.mul_mod]
                congr 1; ring
              have hdiv_eq := mod_div3_eq (2 ^ (h + r + t * Q) * z) (v + t * u * v * 3 ^ j) j
                (by omega) hmul_mod ht1
              have hdiv_rhs : (v + t * u * v * 3 ^ j - 1) / 3 = w0 + t * (u * v) * 3 ^ (j - 1) := by
                have hp : 3 ^ j = 3 * 3 ^ (j - 1) := by
                  conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
                  ring
                have heq : v + t * u * v * 3 ^ j - 1 = (v - 1) + 3 * (t * (u * v) * 3 ^ (j - 1)) := by
                  have : v + t * u * v * 3 ^ j = v + 3 * (t * (u * v) * 3 ^ (j - 1)) := by
                    rw [hp]; ring
                  omega
                rw [heq, Nat.add_mul_div_left _ _ (by decide)]
              rw [hdiv_eq, hdiv_rhs]
            rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
            have huv : (u * v) % 3 ≠ 0 := by
              rw [Nat.mul_mod, hv1, mul_one, Nat.mod_mod]; exact hu
            have hmod_fn : ∀ a₁ a₂ : ℕ, a₁ % 3 = a₂ % 3 →
                E' j (Q - r) (w0 + a₁ * 3 ^ (j - 1)) = E' j (Q - r) (w0 + a₂ * 3 ^ (j - 1)) := by
              intro a₁ a₂ ha
              refine E'_mod_eq j (Q - r) _ _ (by omega) (by omega) (by omega) (by omega) ?_
              have hp : 3 ^ j = 3 * 3 ^ (j - 1) := by
                conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
                ring
              have hmul : (a₁ * 3 ^ (j - 1)) % 3 ^ j = (a₂ * 3 ^ (j - 1)) % 3 ^ j := by
                rw [hp, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, ha]
              rw [Nat.add_mod, hmul, ← Nat.add_mod]
            rw [sum_range3_perm (fun a => E' j (Q - r) (w0 + a * 3 ^ (j - 1))) (u * v) huv hmod_fn,
                E'_lift_zero j (Q - r) w0 (by omega) (by omega) hw0, mul_zero]
          · refine Finset.sum_eq_zero fun t _ => ?_
            have ht1 : ¬((2 ^ (h + r + t * Q) * z) % 3 = 1) := by rw [hmv]; exact hv1
            simp only [ht1, ↓reduceIte]
        rw [hhead, htail, add_zero]

private lemma X'_two_mul (u : ℕ) : X' (2 * u) = -X' u := by
  unfold X'
  have : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases this with h | h | h
  · have h1 : (2 * u) % 3 = 0 := by omega
    simp only [h, h1]; decide
  · have h1 : (2 * u) % 3 = 2 := by omega
    simp only [h, h1]; decide
  · have h1 : (2 * u) % 3 = 1 := by omega
    simp only [h, h1]; decide

private lemma X'_mod (u₁ u₂ : ℕ) (h : u₁ % 3 = u₂ % 3) : X' u₁ = X' u₂ := by
  unfold X'; simp only [h]

private lemma J'_mod (i u₁ u₂ : ℕ) (h : u₁ % 3 ^ (i + 1) = u₂ % 3 ^ (i + 1)) :
    J' i u₁ = J' i u₂ := by
  unfold J'
  have hp : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ]; ring
  have hdvd : 3 ^ i ∣ 3 ^ (i + 1) := ⟨3, by rw [hp]; ring⟩
  have hiff : 3 ^ i ∣ u₁ ↔ 3 ^ i ∣ u₂ := by
    have hm : u₁ % 3 ^ i = u₂ % 3 ^ i := by
      calc u₁ % 3 ^ i = (u₁ % 3 ^ (i + 1)) % 3 ^ i := (Nat.mod_mod_of_dvd u₁ hdvd).symm
        _ = (u₂ % 3 ^ (i + 1)) % 3 ^ i := by rw [h]
        _ = u₂ % 3 ^ i := Nat.mod_mod_of_dvd u₂ hdvd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hm]
  by_cases h1 : 3 ^ i ∣ u₁
  · have h2 : 3 ^ i ∣ u₂ := hiff.mp h1
    simp only [h1, h2, ↓reduceIte]
    refine X'_mod _ _ ?_
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    rw [ha, hb, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
        Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have : (3 ^ i * a) % (3 ^ i * 3) = (3 ^ i * b) % (3 ^ i * 3) := by
      rw [← ha, ← hb, show 3 ^ i * 3 = 3 ^ (i + 1) by rw [hp]; ring]
      exact h
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3) (n := i)) this
  · have h2 : ¬(3 ^ i ∣ u₂) := fun hx => h1 (hiff.mpr hx)
    simp only [h1, h2, ↓reduceIte]

private lemma J'_lift_zero (i u c : ℕ) (hc : c % 3 ≠ 0) :
    ∑ t ∈ Finset.range 3, J' i (u + t * c * 3 ^ i) = 0 := by
  have hdvd : ∀ t : ℕ, 3 ^ i ∣ u + t * c * 3 ^ i ↔ 3 ^ i ∣ u := by
    intro t
    have hd : 3 ^ i ∣ t * c * 3 ^ i := dvd_mul_left _ _
    exact ⟨fun hx => (Nat.dvd_add_left hd).mp hx, fun hx => Nat.dvd_add hx hd⟩
  by_cases hu : 3 ^ i ∣ u
  · obtain ⟨m, hm⟩ := hu
    have hrew : ∀ t ∈ Finset.range 3,
        J' i (u + t * c * 3 ^ i) = X' (m + t * c) := by
      intro t _
      unfold J'
      have ht : 3 ^ i ∣ u + t * c * 3 ^ i := (hdvd t).mpr ⟨m, hm⟩
      simp only [ht, ↓reduceIte]
      have : u + t * c * 3 ^ i = 3 ^ i * (m + t * c) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    rw [Finset.sum_congr rfl hrew]
    have hperm := sum_range3_perm (fun a => X' (m + a)) c hc
      (fun t₁ t₂ h => X'_mod _ _ (by omega))
    rw [hperm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    unfold X'
    have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm3 with h | h | h
    · simp only [show (m + 0) % 3 = 0 by omega, show (m + 1) % 3 = 1 by omega,
        show (m + 2) % 3 = 2 by omega]; decide
    · simp only [show (m + 0) % 3 = 1 by omega, show (m + 1) % 3 = 2 by omega,
        show (m + 2) % 3 = 0 by omega]; decide
    · simp only [show (m + 0) % 3 = 2 by omega, show (m + 1) % 3 = 0 by omega,
        show (m + 2) % 3 = 1 by omega]; decide
  · refine Finset.sum_eq_zero fun t _ => ?_
    unfold J'
    have ht : ¬(3 ^ i ∣ u + t * c * 3 ^ i) := fun hx => hu ((hdvd t).mp hx)
    simp only [ht, ↓reduceIte]

private lemma J'_mul3_left (i u : ℕ) : J' (i + 1) (3 * u) = J' i u := by
  unfold J'
  have hp : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ]; ring
  have hiff : 3 ^ (i + 1) ∣ 3 * u ↔ 3 ^ i ∣ u := by
    rw [hp]
    exact mul_dvd_mul_iff_left (by decide)
  by_cases h : 3 ^ i ∣ u
  · simp only [hiff.mpr h, h, ↓reduceIte]
    rw [hp, Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]
  · simp only [h, show ¬(3 ^ (i + 1) ∣ 3 * u) from fun hx => h (hiff.mp hx), ↓reduceIte]

private lemma J'_mul2_left (i u : ℕ) : J' i (2 * u) = -J' i u := by
  unfold J'
  have hcop : Nat.Coprime (3 ^ i) 2 := Nat.Coprime.pow_left i (by decide)
  have hiff : 3 ^ i ∣ 2 * u ↔ 3 ^ i ∣ u :=
    ⟨fun hx => hcop.dvd_of_dvd_mul_left hx, fun hx => dvd_mul_of_dvd_right hx 2⟩
  by_cases h : 3 ^ i ∣ u
  · obtain ⟨m, hm⟩ := h
    have h1 : 3 ^ i ∣ u := ⟨m, hm⟩
    have h2 : 3 ^ i ∣ 2 * u := hiff.mpr h1
    simp only [h2, h1, ↓reduceIte]
    rw [hm, show 2 * (3 ^ i * m) = 3 ^ i * (2 * m) by ring,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 3 ^ i),
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 3 ^ i), X'_two_mul]
  · simp only [h, show ¬(3 ^ i ∣ 2 * u) from fun hx => h (hiff.mp hx), ↓reduceIte, neg_zero]

private lemma pow2_gen_mod_pow3 (m z : ℕ) (hm : 1 ≤ m) (hz : z % 3 ≠ 0) :
    ∃ k : ℕ, 2 ^ k % 3 ^ m = z % 3 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [zero_add, pow_one]
      have hz3 : z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hz3 with h | h
      · exact ⟨0, by rw [h]; decide⟩
      · exact ⟨1, by rw [h]; decide⟩
    · obtain ⟨k0, hk0⟩ := ih (by omega)
      obtain ⟨u, hu, hpowu⟩ := lte_pow2_q m (by omega)
      have h3dm : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have h2k_mod3 : 2 ^ k0 % 3 = z % 3 := by
        calc 2 ^ k0 % 3 = (2 ^ k0 % 3 ^ m) % 3 := (Nat.mod_mod_of_dvd _ h3dm).symm
          _ = (z % 3 ^ m) % 3 := by rw [hk0]
          _ = z % 3 := Nat.mod_mod_of_dvd _ h3dm
      have hpow_step : ∀ t : ℕ,
          2 ^ (k0 + t * q' m) % 3 ^ (m + 1) = (2 ^ k0 + t * (2 ^ k0 * u) * 3 ^ m) % 3 ^ (m + 1) := by
        intro t
        rw [pow_add, Nat.mul_mod, pow_q_mul_mod_u m u t (by omega) hpowu, ← Nat.mul_mod]
        congr 1; ring
      have hc : (2 ^ k0 * u) % 3 ≠ 0 := by
        rw [Nat.mul_mod, h2k_mod3]
        have hz3 : z % 3 = 1 ∨ z % 3 = 2 := by omega
        rcases hz3 with h | h
        · rw [h]; omega
        · rw [h]; omega
      have hpm : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
      set target := (z % 3 ^ (m + 1) + 3 ^ (m + 1) - 2 ^ k0 % 3 ^ (m + 1)) / 3 ^ m
      have hquot : 3 ^ m ∣ (z % 3 ^ (m + 1) + 3 ^ (m + 1) - 2 ^ k0 % 3 ^ (m + 1)) := by
        have h1 : (z % 3 ^ (m + 1)) % 3 ^ m = (2 ^ k0 % 3 ^ (m + 1)) % 3 ^ m := by
          have hd : 3 ^ m ∣ 3 ^ (m + 1) := ⟨3, by rw [hpm]; ring⟩
          rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, hk0]
        have h2 : 2 ^ k0 % 3 ^ (m + 1) ≤ z % 3 ^ (m + 1) + 3 ^ (m + 1) := by
          have := Nat.mod_lt (2 ^ k0) (Nat.pow_pos (by decide : 0 < 3) (n := m + 1)); omega
        have hmod_eq : (z % 3 ^ (m + 1) + 3 ^ (m + 1)) % 3 ^ m =
            (2 ^ k0 % 3 ^ (m + 1)) % 3 ^ m := by
          rw [Nat.add_mod, show 3 ^ (m + 1) % 3 ^ m = 0 by rw [hpm, mul_comm, Nat.mul_mod_right],
            Nat.add_zero, Nat.mod_mod, h1]
        exact dvd_sub_of_mod_eq _ _ _ h2 hmod_eq
      have hpick : ∃ t : ℕ, (t * (2 ^ k0 * u)) % 3 = target % 3 := by
        set c := (2 ^ k0 * u) % 3
        have hc' : c = 1 ∨ c = 2 := by omega
        have ht' : target % 3 = 0 ∨ target % 3 = 1 ∨ target % 3 = 2 := by omega
        rcases hc' with hcc | hcc <;> rcases ht' with htt | htt | htt
        · exact ⟨0, by rw [zero_mul, Nat.zero_mod, htt]⟩
        · exact ⟨1, by rw [Nat.mul_mod, htt]; change (1 % 3 * c) % 3 = 1; rw [hcc]⟩
        · exact ⟨2, by rw [Nat.mul_mod, htt]; change (2 % 3 * c) % 3 = 2; rw [hcc]⟩
        · exact ⟨0, by rw [zero_mul, Nat.zero_mod, htt]⟩
        · exact ⟨2, by rw [Nat.mul_mod, htt]; change (2 % 3 * c) % 3 = 1; rw [hcc]⟩
        · exact ⟨1, by rw [Nat.mul_mod, htt]; change (1 % 3 * c) % 3 = 2; rw [hcc]⟩
      obtain ⟨t, ht⟩ := hpick
      refine ⟨k0 + t * q' m, ?_⟩
      rw [hpow_step t]
      obtain ⟨q0, hq0⟩ := hquot
      have htar : target = q0 := by
        simp only [target, hq0]
        exact Nat.mul_div_cancel_left q0 (Nat.pow_pos (by decide))
      have hmod_add : (t * (2 ^ k0 * u) * 3 ^ m) % 3 ^ (m + 1) = (q0 * 3 ^ m) % 3 ^ (m + 1) := by
        rw [hpm, mul_comm 3 (3 ^ m), mul_comm (t * (2 ^ k0 * u)) (3 ^ m), mul_comm q0 (3 ^ m),
          Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ht, htar]
      have hle2 : 2 ^ k0 % 3 ^ (m + 1) ≤ z % 3 ^ (m + 1) + 3 ^ (m + 1) := by
        have := Nat.mod_lt (2 ^ k0) (Nat.pow_pos (by decide : 0 < 3) (n := m + 1)); omega
      calc (2 ^ k0 + t * (2 ^ k0 * u) * 3 ^ m) % 3 ^ (m + 1)
          = (2 ^ k0 % 3 ^ (m + 1) + (t * (2 ^ k0 * u) * 3 ^ m) % 3 ^ (m + 1)) % 3 ^ (m + 1) :=
              Nat.add_mod _ _ _
        _ = (2 ^ k0 % 3 ^ (m + 1) + (q0 * 3 ^ m) % 3 ^ (m + 1)) % 3 ^ (m + 1) := by rw [hmod_add]
        _ = (2 ^ k0 % 3 ^ (m + 1) + q0 * 3 ^ m) % 3 ^ (m + 1) := by rw [Nat.add_mod_mod]
        _ = (z % 3 ^ (m + 1) + 3 ^ (m + 1)) % 3 ^ (m + 1) := by
              congr 1; rw [mul_comm q0, ← hq0]; omega
        _ = z % 3 ^ (m + 1) := by rw [Nat.add_mod_right, Nat.mod_mod]

private lemma sum_Icc_shift (f : ℕ → ℤ) (Q : ℕ) (hQ : 1 ≤ Q) (hper : f (Q + 1) = f 1) :
    ∑ h ∈ Finset.Icc 1 Q, f (h + 1) = ∑ h ∈ Finset.Icc 1 Q, f h := by
  have h1 : Finset.Icc 1 Q = insert Q (Finset.Icc 1 (Q - 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1not : Q ∉ Finset.Icc 1 (Q - 1) := by simp only [Finset.mem_Icc]; omega
  have h2 : Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2not : (1 : ℕ) ∉ Finset.Icc 2 Q := by simp only [Finset.mem_Icc]; omega
  conv_lhs => rw [h1, Finset.sum_insert h1not, hper, add_comm]
  conv_rhs => rw [h2, Finset.sum_insert h2not]
  rw [add_comm (f 1)]
  congr 1
  refine Finset.sum_bij (fun h _ => h + 1) ?_ ?_ ?_ ?_
  · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
  · intro _ _ _ _ heq; omega
  · intro c hc; simp only [Finset.mem_Icc] at hc
    exact ⟨c - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro _ _; rfl

private lemma sum_Icc_period_mul (f : ℕ → ℤ) (Q k : ℕ)
    (hper : ∀ h : ℕ, 1 ≤ h → f (h + Q) = f h) :
    ∑ h ∈ Finset.Icc 1 (k * Q), f h = (k : ℤ) * ∑ h ∈ Finset.Icc 1 Q, f h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hunion : Finset.Icc 1 ((k + 1) * Q) =
        Finset.Icc 1 (k * Q) ∪ Finset.Icc (k * Q + 1) ((k + 1) * Q) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]
      have : (k + 1) * Q = k * Q + Q := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (k * Q)) (Finset.Icc (k * Q + 1) ((k + 1) * Q)) := by
      rw [Finset.disjoint_left]; intro h h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, ih]
    have hshift : ∑ h ∈ Finset.Icc (k * Q + 1) ((k + 1) * Q), f h =
        ∑ h ∈ Finset.Icc 1 Q, f h := by
      have hstep : ∀ n h : ℕ, 1 ≤ h → f (h + n * Q) = f h := by
        intro n
        induction n with
        | zero => intro h _; simp
        | succ n ihn =>
          intro h hh
          rw [Nat.add_mul, one_mul, ← add_assoc, hper _ (by omega), ihn h hh]
      refine Finset.sum_bij (fun h _ => h - k * Q) ?_ ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_Icc] at hh ⊢
        have : (k + 1) * Q = k * Q + Q := by ring
        omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro r hr; simp only [Finset.mem_Icc] at hr
        have : (k + 1) * Q = k * Q + Q := by ring
        exact ⟨r + k * Q, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro h hh; simp only [Finset.mem_Icc] at hh
        have : f h = f ((h - k * Q) + k * Q) := by congr 1; omega
        rw [this, hstep k _ (by omega)]
    rw [hshift]
    push_cast
    ring

private def S' (i z : ℕ) : ℤ := ∑ h ∈ Finset.Icc 1 (q' (i + 1)), E' (i + 1) h z
private def R' (i z : ℕ) : ℤ :=
  (q' (i + 1) : ℤ) * (-3 : ℤ) ^ (i - 1) * (J' i (2 * z + 1) + J' i (z + 1))

private lemma S'_mod (i z₁ z₂ : ℕ) (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂)
    (hm : z₁ % 3 ^ (i + 1) = z₂ % 3 ^ (i + 1)) : S' i z₁ = S' i z₂ :=
  Finset.sum_congr rfl fun h hh =>
    E'_mod_eq (i + 1) h z₁ z₂ (by omega) (Finset.mem_Icc.mp hh).1 hz₁ hz₂ hm

private lemma R'_mod (i z₁ z₂ : ℕ) (hm : z₁ % 3 ^ (i + 1) = z₂ % 3 ^ (i + 1)) :
    R' i z₁ = R' i z₂ := by
  unfold R'
  have h1 : (2 * z₁ + 1) % 3 ^ (i + 1) = (2 * z₂ + 1) % 3 ^ (i + 1) := by
    rw [Nat.add_mod, Nat.mul_mod, hm, ← Nat.mul_mod, ← Nat.add_mod]
  have h2 : (z₁ + 1) % 3 ^ (i + 1) = (z₂ + 1) % 3 ^ (i + 1) := by
    rw [Nat.add_mod, hm, ← Nat.add_mod]
  rw [J'_mod i _ _ h1, J'_mod i _ _ h2]

private lemma S'_base (z : ℕ) (hz : 1 ≤ z) : S' 1 z = R' 1 z := by
  have hm := S'_mod 1 z (z % 9 + 9) hz (by omega) (by
    rw [show (3 : ℕ) ^ (1 + 1) = 9 by decide, Nat.add_mod_right, Nat.mod_mod])
  have hr := R'_mod 1 z (z % 9 + 9) (by
    rw [show (3 : ℕ) ^ (1 + 1) = 9 by decide, Nat.add_mod_right, Nat.mod_mod])
  rw [hm, hr]
  have hz9 : z % 9 = 0 ∨ z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 3 ∨ z % 9 = 4 ∨
      z % 9 = 5 ∨ z % 9 = 6 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
  have hS : ∀ w : ℕ, 1 ≤ w →
      S' 1 w = ∑ h ∈ Finset.Icc 1 6, ∑ b ∈ Finset.Ico 1 h,
        if (2 ^ b * w) % 3 = 1 then
          (6 : ℤ) * (if (2 ^ (h - b) * ((2 ^ b * w - 1) / 3)) % 3 = 1 then 1 else 0) - 2
        else 0 := by
    intro w hw
    unfold S'
    rw [show q' (1 + 1) = 6 by decide]
    exact Finset.sum_congr rfl fun h hh => E'_sum_two h w (Finset.mem_Icc.mp hh).1 hw
  rcases hz9 with h | h | h | h | h | h | h | h | h
  · rw [h, hS 9 (by decide)]; decide
  · rw [h, hS 10 (by decide)]; decide
  · rw [h, hS 11 (by decide)]; decide
  · rw [h, hS 12 (by decide)]; decide
  · rw [h, hS 13 (by decide)]; decide
  · rw [h, hS 14 (by decide)]; decide
  · rw [h, hS 15 (by decide)]; decide
  · rw [h, hS 16 (by decide)]; decide
  · rw [h, hS 17 (by decide)]; decide

private lemma S'_diff (i z : ℕ) (hi : 1 ≤ i) (hz : 1 ≤ z) :
    S' (i + 1) z - S' (i + 1) (2 * z) =
      if z % 3 = 2 then 9 * S' i ((2 * z - 1) / 3) else 0 := by
  have hQ : 1 ≤ q' (i + 2) := by
    unfold q'; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hq3 : q' (i + 2) = 3 * q' (i + 1) := by
    unfold q'
    rw [show i + 2 - 1 = (i + 1 - 1) + 1 by omega, pow_succ]
    ring
  have hsh : S' (i + 1) z = ∑ h ∈ Finset.Icc 1 (q' (i + 2)), E' (i + 2) (h + 1) z := by
    symm
    exact sum_Icc_shift (fun h => E' (i + 2) h z) (q' (i + 2)) hQ
      (by
        rw [add_comm (q' (i + 2)) 1]
        exact E'_period (i + 2) 1 z (by omega) le_rfl hz)
  have hstep : ∑ h ∈ Finset.Icc 1 (q' (i + 2)), E' (i + 2) (h + 1) z =
      S' (i + 1) (2 * z) +
        if z % 3 = 2 then 3 * ∑ h ∈ Finset.Icc 1 (q' (i + 2)), E' (i + 1) h ((2 * z - 1) / 3) else 0 := by
    have hcongr := Finset.sum_congr (s₁ := Finset.Icc 1 (q' (i + 2))) rfl fun h hh =>
      E'_step_ge3 (i + 2) h z (by omega) (Finset.mem_Icc.mp hh).1 hz
    rw [show i + 2 - 1 = i + 1 by omega] at hcongr
    rw [hcongr, Finset.sum_add_distrib]
    congr 1
    by_cases h2 : z % 3 = 2
    · simp only [h2, ↓reduceIte, ← Finset.mul_sum]
    · simp only [h2, ↓reduceIte, Finset.sum_const_zero]
  rw [hsh, hstep]
  by_cases h2 : z % 3 = 2
  · simp only [h2, ↓reduceIte, add_sub_cancel_left]
    rw [hq3, sum_Icc_period_mul (fun h => E' (i + 1) h ((2 * z - 1) / 3)) (q' (i + 1)) 3
      (fun h hh => E'_period (i + 1) h ((2 * z - 1) / 3) (by omega) hh (by omega))]
    unfold S'
    push_cast
    ring
  · simp only [h2, ↓reduceIte, add_zero, sub_self]

private lemma R'_diff (i z : ℕ) (hi : 1 ≤ i) (hz : 1 ≤ z) :
    R' (i + 1) z - R' (i + 1) (2 * z) =
      if z % 3 = 2 then 9 * R' i ((2 * z - 1) / 3) else 0 := by
  unfold R'
  have hq3 : q' (i + 2) = 3 * q' (i + 1) := by
    unfold q'
    rw [show i + 2 - 1 = (i + 1 - 1) + 1 by omega, pow_succ]
    ring
  have hpow : (-3 : ℤ) ^ i = (-3) * (-3 : ℤ) ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    ring
  simp only [Nat.add_sub_cancel]
  have hsub :
      (q' (i + 2) : ℤ) * (-3 : ℤ) ^ i * (J' (i + 1) (2 * z + 1) + J' (i + 1) (z + 1)) -
      (q' (i + 2) : ℤ) * (-3 : ℤ) ^ i * (J' (i + 1) (2 * (2 * z) + 1) + J' (i + 1) (2 * z + 1)) =
      (q' (i + 2) : ℤ) * (-3 : ℤ) ^ i * (J' (i + 1) (z + 1) - J' (i + 1) (4 * z + 1)) := by
    rw [show 2 * (2 * z) + 1 = 4 * z + 1 by ring]; ring
  rw [hsub]
  by_cases h2 : z % 3 = 2
  · simp only [h2, ↓reduceIte]
    set w := (2 * z - 1) / 3
    have hw_eq : 3 * w = 2 * z - 1 := by omega
    have h4z : 4 * z + 1 = 3 * (2 * w + 1) := by omega
    have h2z : 2 * (z + 1) = 3 * (w + 1) := by omega
    have hJ1 : J' (i + 1) (4 * z + 1) = J' i (2 * w + 1) := by rw [h4z, J'_mul3_left]
    have hJ2 : J' (i + 1) (z + 1) = -J' i (w + 1) := by
      have := J'_mul2_left (i + 1) (z + 1)
      rw [h2z, J'_mul3_left] at this
      linarith
    rw [hJ1, hJ2, hq3, hpow]
    push_cast
    ring
  · simp only [h2, ↓reduceIte]
    have h3a : ¬(3 ^ (i + 1) ∣ z + 1) := fun hd =>
      h2 (by
        have h3d : 3 ∣ z + 1 := dvd_trans (dvd_pow_self 3 (by omega)) hd
        omega)
    have h3b : ¬(3 ^ (i + 1) ∣ 4 * z + 1) := fun hd =>
      h2 (by
        have h3d : 3 ∣ 4 * z + 1 := dvd_trans (dvd_pow_self 3 (by omega)) hd
        omega)
    unfold J'
    simp only [h3a, h3b, ↓reduceIte, sub_self, mul_zero]

private lemma S'_eq_R' (i z : ℕ) (hi : 1 ≤ i) (hz : 1 ≤ z) (hz3 : z % 3 ≠ 0) :
    S' i z = R' i z := by
  induction i generalizing z with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0; exact S'_base z hz
    · have hi1 : 1 ≤ i := by omega
      set Δ : ℕ → ℤ := fun w => S' (i + 1) w - R' (i + 1) w
      have hΔ_mod : ∀ w₁ w₂ : ℕ, 1 ≤ w₁ → 1 ≤ w₂ → w₁ % 3 ^ (i + 2) = w₂ % 3 ^ (i + 2) →
          Δ w₁ = Δ w₂ := fun w₁ w₂ h1 h2 hm => by
        simp only [Δ, S'_mod (i + 1) w₁ w₂ h1 h2 hm, R'_mod (i + 1) w₁ w₂ hm]
      have hΔ_double : ∀ w : ℕ, 1 ≤ w → w % 3 ≠ 0 → Δ (2 * w) = Δ w := by
        intro w hw hw3
        have hSD := S'_diff i w hi1 hw
        have hRD := R'_diff i w hi1 hw
        have heq_diff :
            (if w % 3 = 2 then 9 * S' i ((2 * w - 1) / 3) else 0) =
            (if w % 3 = 2 then 9 * R' i ((2 * w - 1) / 3) else 0) := by
          by_cases h2 : w % 3 = 2
          · simp only [h2, ↓reduceIte]
            congr 1
            have hwp : 1 ≤ (2 * w - 1) / 3 := by omega
            by_cases hw3' : ((2 * w - 1) / 3) % 3 = 0
            · have hS0 : S' i ((2 * w - 1) / 3) = 0 := by
                unfold S'
                exact Finset.sum_eq_zero fun h hh =>
                  E'_div3_zero (i + 1) h _ (by omega) (Finset.mem_Icc.mp hh).1 hwp hw3'
              have hR0 : R' i ((2 * w - 1) / 3) = 0 := by
                unfold R'
                set u := (2 * w - 1) / 3
                have hn1 : ¬(3 ^ i ∣ 2 * u + 1) := fun hd => by
                  have := dvd_trans (dvd_pow_self 3 (by omega)) hd; omega
                have hn2 : ¬(3 ^ i ∣ u + 1) := fun hd => by
                  have := dvd_trans (dvd_pow_self 3 (by omega)) hd; omega
                unfold J'
                simp only [hn1, hn2, ↓reduceIte, add_zero, mul_zero]
              rw [hS0, hR0]
            · exact ih _ hi1 hwp hw3'
          · simp only [h2, ↓reduceIte]
        simp only [Δ]
        linarith
      have hΔ_pow2 : ∀ k : ℕ, Δ (2 ^ k) = Δ 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, mul_comm, hΔ_double (2 ^ k) (Nat.two_pow_pos k) (pow2_not_dvd3 k), ihk]
      have hΔ_const : ∀ w : ℕ, 1 ≤ w → w % 3 ≠ 0 → Δ w = Δ 1 := by
        intro w hw hw3
        obtain ⟨k, hk⟩ := pow2_gen_mod_pow3 (i + 2) w (by omega) hw3
        rw [← hΔ_mod (2 ^ k) w (Nat.two_pow_pos k) hw hk, hΔ_pow2 k]
      have hsum_zero : ∑ t ∈ Finset.range 3, Δ (1 + t * 3 ^ (i + 1)) = 0 := by
        simp only [Δ, Finset.sum_sub_distrib]
        have hS0 : ∑ t ∈ Finset.range 3, S' (i + 1) (1 + t * 3 ^ (i + 1)) = 0 := by
          unfold S'
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun h hh => by
            have := E'_lift_zero (i + 2) h 1 (by omega) (Finset.mem_Icc.mp hh).1 le_rfl
            simpa only [show i + 2 - 1 = i + 1 by omega] using this
        have hR0 : ∑ t ∈ Finset.range 3, R' (i + 1) (1 + t * 3 ^ (i + 1)) = 0 := by
          unfold R'
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have hJ1 : ∑ t ∈ Finset.range 3, J' (i + 1) (2 * (1 + t * 3 ^ (i + 1)) + 1) = 0 := by
            have heq : ∀ t ∈ Finset.range 3,
                J' (i + 1) (2 * (1 + t * 3 ^ (i + 1)) + 1) =
                J' (i + 1) (3 + t * 2 * 3 ^ (i + 1)) := fun t _ => by congr 1; ring
            rw [Finset.sum_congr rfl heq]
            exact J'_lift_zero (i + 1) 3 2 (by decide)
          have hJ2 : ∑ t ∈ Finset.range 3, J' (i + 1) ((1 + t * 3 ^ (i + 1)) + 1) = 0 := by
            have heq : ∀ t ∈ Finset.range 3,
                J' (i + 1) ((1 + t * 3 ^ (i + 1)) + 1) =
                J' (i + 1) (2 + t * 1 * 3 ^ (i + 1)) := fun t _ => by congr 1; ring
            rw [Finset.sum_congr rfl heq]
            exact J'_lift_zero (i + 1) 2 1 (by decide)
          rw [hJ1, hJ2, add_zero, mul_zero]
        rw [hS0, hR0, sub_self]
      have h3Δ : 3 * Δ 1 = 0 := by
        have hconst_sum : ∑ t ∈ Finset.range 3, Δ (1 + t * 3 ^ (i + 1)) = 3 * Δ 1 := by
          have : ∀ t ∈ Finset.range 3, Δ (1 + t * 3 ^ (i + 1)) = Δ 1 := fun t _ =>
            hΔ_const _ (by omega) (by
              have hd : 3 ∣ t * 3 ^ (i + 1) := Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) t
              rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]; decide)
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]
          simp
        linarith
      have hΔ1 : Δ 1 = 0 := by linarith
      have hΔz : Δ z = 0 := by rw [hΔ_const z hz hz3, hΔ1]
      exact sub_eq_zero.mp hΔz

theorem Conjectures.Collatz.InverseLiftPeriods : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let F : ℕ → ℕ → ℕ → ℕ := fun n k z => ((Finset.Icc 1 (2 ^ n * z)).filter (fun x => V n x = z ∧ ((Finset.range n).filter (fun j => V j x % 2 = 1)).card = k)).card; 
    let q : ℕ → ℕ := fun j => 2 * 3^(j-1);
    let a : ℕ → ℕ → ℕ → ℤ := fun j h z => if j = 0 then 1 else ((q j * F h j z : ℕ) : ℤ);
    let E : ℕ → ℕ → ℕ → ℤ := fun j h z => a j h z - a j (h-1) z - a (j-1) (h-1) z;
    let X : ℕ → ℤ := fun u => if u % 3 = 1 then 1 else if u % 3 = 2 then -1 else 0;
    let J : ℕ → ℕ → ℤ := fun i u => if 3^i ∣ u then X (u / 3^i) else 0;
    ∀ z : ℕ, z % 3 ≠ 0 →
      (∀ h j : ℕ, 1 ≤ h → 1 ≤ j → E j (h + q j) z = E j h z) ∧
      (∀ h j : ℕ, 1 ≤ h → 2 ≤ j → (∑ t ∈ Finset.range 3, E j h (z + t * 3^(j-1))) = 0) ∧
      (∀ i : ℕ, 1 ≤ i →
        (∑ h ∈ Finset.Icc 1 (q (i+1)), E (i+1) h z) =
          (q (i+1) : ℤ) * (-3 : ℤ)^(i-1) * (J i (2*z+1) + J i (z+1))))) := by
  intro T V F q a E X J z hz3
  have hz : 1 ≤ z := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro h j hh hj
    exact E'_period j h z hj hh hz
  · intro h j hh hj
    exact E'_lift_zero j h z hj hh hz
  · intro i hi
    exact S'_eq_R' i z hi hz hz3
