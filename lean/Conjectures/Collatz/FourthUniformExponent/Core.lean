import Mathlib

/-!
Uniform exponential decay of the collision probability for the first-half tag.

We split at n ≤ 10^80 k. The bounded-ratio proof extends the tilt argument in
FourthShortFibre. At larger ratios we group trajectories a short distance past
the midpoint and use a small-atom estimate for the offset of that block.
The estimate follows from a Riesz product on separated frequencies, after
partitioning positions into boxes and keeping the singleton boxes.

Adapted from the Apache-2.0 sources in goldbach-proofs, commit
4dda73d8231ebb9a5fd1506ede9100964594a6fe, under lean/Conjectures/Collatz:
ReturnQuotient, ReturnShift, GapRank, ReturnUnits, FourthFibreDecay,
FourthShortFibre. The arithmetic and count estimates are included here so
that only Mathlib is needed.
-/

namespace FourthUniformInternal

-- ReturnQuotient
section
private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => colTn i x % 2 = 1)
private def colK (n x : ℕ) : ℕ := (colW n x).card

private lemma shift_aux :
    ∀ n x a : ℕ, colW n (x + 2 ^ n * a) = colW n x ∧ colTn n (x + 2 ^ n * a) = colTn n x + 3 ^ (colK n x) * a
  | 0, x, a => by
    have h0 : ∀ y, colW 0 y = ∅ := fun y => by simp [colW]
    simp [colK, colTn, h0]
  | n + 1, x, a => by
    have hpow : x + 2 ^ (n + 1) * a = x + 2 ^ n * (2 * a) := by ring
    obtain ⟨hW, hT⟩ := shift_aux n x (2 * a)
    rw [← hpow] at hW hT
    have hT' : colTn n (x + 2 ^ (n + 1) * a) = colTn n x + 2 * (3 ^ colK n x * a) := by rw [hT]; ring
    have hpar : colTn n (x + 2 ^ (n + 1) * a) % 2 = colTn n x % 2 := by rw [hT']; omega
    have hW1 : colW (n + 1) (x + 2 ^ (n + 1) * a) = colW (n + 1) x := by
      ext i
      simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hi, hp⟩
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n (x + 2 ^ (n + 1) * a) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [hW] at hmem; exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [← hpar]; exact hp
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [← hW] at hmem; exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [hpar]; exact hp
    refine ⟨hW1, ?_⟩
    change colT (colTn n (x + 2 ^ (n + 1) * a)) = colT (colTn n x) + 3 ^ colK (n + 1) x * a
    have hnotmem : n ∉ colW n x := by simp [colW]
    have hWsucc : colW (n + 1) x = if colTn n x % 2 = 1 then insert n (colW n x) else colW n x := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    unfold colT
    by_cases hev : colTn n x % 2 = 0
    · have hK : colK (n + 1) x = colK n x := by unfold colK; rw [hWsucc, ite_eq_right (by omega)]
      rw [hK, ite_eq_left (by rw [hpar]; exact hev), ite_eq_left hev, hT']; omega
    · have hK : colK (n + 1) x = colK n x + 1 := by
        unfold colK; rw [hWsucc, ite_eq_left (by omega), Finset.card_insert_of_notMem hnotmem]
      rw [hK, ite_eq_right (by rw [hpar]; exact hev), ite_eq_right hev, hT', pow_succ]
      have hmul : 3 * (colTn n x + 2 * (3 ^ colK n x * a)) + 1 =
          (3 * colTn n x + 1) + 2 * (3 ^ colK n x * 3 * a) := by ring
      rw [hmul]; omega

private lemma rem_lt : ∀ n b : ℕ, b < 2 ^ n → colTn n b < 3 ^ (colK n b)
  | 0, b, hb => by
    have hb0 : b = 0 := by omega
    subst hb0
    have h0 : colW 0 0 = ∅ := by simp [colW]
    simp [colK, h0, colTn]
  | n + 1, b, hb => by
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
    have hbn : b / 2 ^ n ≤ 1 := by
      have : b < 2 ^ n * 2 := by omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (show b < 2 ^ n * 2 by omega))
    have hrem : b % 2 ^ n < 2 ^ n := Nat.mod_lt b (Nat.pow_pos (by decide))
    have hsplit : b = b % 2 ^ n + 2 ^ n * (b / 2 ^ n) := by
      have := Nat.div_add_mod b (2 ^ n); omega
    obtain ⟨hW, hT⟩ := shift_aux n (b % 2 ^ n) (b / 2 ^ n)
    rw [← hsplit] at hW hT
    have hKeq : colK n b = colK n (b % 2 ^ n) := congrArg Finset.card hW
    have hlt0 : colTn n (b % 2 ^ n) < 3 ^ (colK n b) := by
      rw [hKeq]; exact rem_lt n (b % 2 ^ n) hrem
    have hlt2 : colTn n b < 2 * 3 ^ (colK n b) := by
      rw [hT, ← hKeq]
      have hmul : 3 ^ colK n b * (b / 2 ^ n) ≤ 3 ^ colK n b * 1 := Nat.mul_le_mul_left _ hbn
      omega
    have hnotmem : n ∉ colW n b := by simp [colW]
    have hWsucc : colW (n + 1) b = if colTn n b % 2 = 1 then insert n (colW n b) else colW n b := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    change colT (colTn n b) < 3 ^ colK (n + 1) b
    unfold colT
    by_cases hev : colTn n b % 2 = 0
    · have hK : colK (n + 1) b = colK n b := by unfold colK; rw [hWsucc, ite_eq_right (by omega)]
      rw [hK, ite_eq_left hev]; omega
    · have hK : colK (n + 1) b = colK n b + 1 := by
        unfold colK; rw [hWsucc, ite_eq_left (by omega), Finset.card_insert_of_notMem hnotmem]
      rw [hK, ite_eq_right hev, pow_succ]; omega

private lemma quotient_eq (n x : ℕ) : colTn n x / 3 ^ (colK n x) = x / 2 ^ n := by
  have hrem : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (Nat.pow_pos (by decide))
  have hsplit : x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := by
    have := Nat.div_add_mod x (2 ^ n); omega
  obtain ⟨hW, hT⟩ := shift_aux n (x % 2 ^ n) (x / 2 ^ n)
  rw [← hsplit] at hW hT
  have hKeq : colK n x = colK n (x % 2 ^ n) := congrArg Finset.card hW
  have hlt : colTn n (x % 2 ^ n) < 3 ^ colK n x := by
    rw [hKeq]; exact rem_lt n (x % 2 ^ n) hrem
  rw [hT, ← hKeq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, zero_add]

theorem Conjectures.Collatz.ReturnQuotient : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n x : ℕ, Tn n x / 3 ^ (K n x) = x / 2 ^ n)) := by
  exact quotient_eq
end

-- ReturnShift
section
private lemma return_shift_aux :
    ∀ n x a : ℕ, colW n (x + 2 ^ n * a) = colW n x ∧ colTn n (x + 2 ^ n * a) = colTn n x + 3 ^ (colK n x) * a
  | 0, x, a => by
    have h0 : ∀ y, colW 0 y = ∅ := fun y => by simp [colW]
    simp [colK, colTn, h0]
  | n + 1, x, a => by
    have hpow : x + 2 ^ (n + 1) * a = x + 2 ^ n * (2 * a) := by ring
    obtain ⟨hW, hT⟩ := return_shift_aux n x (2 * a)
    rw [← hpow] at hW hT
    have hT' : colTn n (x + 2 ^ (n + 1) * a) = colTn n x + 2 * (3 ^ colK n x * a) := by
      rw [hT]; ring
    have hpar : colTn n (x + 2 ^ (n + 1) * a) % 2 = colTn n x % 2 := by
      rw [hT']; omega
    have hW1 : colW (n + 1) (x + 2 ^ (n + 1) * a) = colW (n + 1) x := by
      ext i
      simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hi, hp⟩
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n (x + 2 ^ (n + 1) * a) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [hW] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [← hpar]; exact hp
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [← hW] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [hpar]; exact hp
    refine ⟨hW1, ?_⟩
    change colT (colTn n (x + 2 ^ (n + 1) * a)) = colT (colTn n x) + 3 ^ colK (n + 1) x * a
    have hnotmem : n ∉ colW n x := by simp [colW]
    have hWsucc : colW (n + 1) x = if colTn n x % 2 = 1 then insert n (colW n x) else colW n x := by
      unfold colW
      rw [Finset.range_add_one, Finset.filter_insert]
    unfold colT
    by_cases hev : colTn n x % 2 = 0
    · have hodd : ¬ (colTn n x % 2 = 1) := by omega
      have hK : colK (n + 1) x = colK n x := by
        unfold colK; rw [hWsucc, ite_eq_right hodd]
      rw [hK, ite_eq_left (by rw [hpar]; exact hev), ite_eq_left hev, hT']
      omega
    · have hodd : colTn n x % 2 = 1 := by omega
      have hK : colK (n + 1) x = colK n x + 1 := by
        unfold colK; rw [hWsucc, ite_eq_left hodd, Finset.card_insert_of_notMem hnotmem]
      rw [hK, ite_eq_right (by rw [hpar]; exact hev), ite_eq_right hev, hT', pow_succ]
      have hmul : 3 * (colTn n x + 2 * (3 ^ colK n x * a)) + 1 =
          (3 * colTn n x + 1) + 2 * (3 ^ colK n x * 3 * a) := by ring
      rw [hmul]
      omega

theorem Conjectures.Collatz.ReturnShift : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n x a : ℕ, W n (x + 2 ^ n * a) = W n x ∧ Tn n (x + 2 ^ n * a) = Tn n x + 3 ^ (K n x) * a)) := by
  exact return_shift_aux
end

-- GapRank
section
private lemma two_pow_two_mul_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private lemma pow_mod3_shift2 (k r z : ℕ) :
    2 ^ (2 * k + r) * z % 3 = 2 ^ r * (z % 3) % 3 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * k)), two_pow_two_mul_mod3, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma two_pow_six_mul_mod9 (k : ℕ) : 2 ^ (6 * k) % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private lemma pow_mod9_shift6 (k r z : ℕ) :
    2 ^ (6 * k + r) * z % 9 = 2 ^ r * (z % 9) % 9 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (6 * k)), two_pow_six_mul_mod9, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma pow_mod3_shift6 (k r z : ℕ) :
    2 ^ (6 * k + r) * z % 3 = 2 ^ r * (z % 9) % 3 := by
  have h := pow_mod9_shift6 k r z
  omega

private lemma rank_strict_mono (P : ℕ → Prop) [DecidablePred P] {b1 b2 : ℕ}
    (hlt : b1 < b2) (hb2 : P b2) :
    ((Finset.Icc 1 b1).filter P).card < ((Finset.Icc 1 b2).filter P).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  · intro heq
    have hmem : b2 ∈ (Finset.Icc 1 b2).filter P := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_refl _⟩, hb2⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    omega

private lemma rank_unique (P : ℕ → Prop) [DecidablePred P] {b1 b2 : ℕ}
    (hb1 : P b1) (hb2 : P b2)
    (heq : ((Finset.Icc 1 b1).filter P).card = ((Finset.Icc 1 b2).filter P).card) :
    b1 = b2 := by
  rcases lt_trichotomy b1 b2 with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (rank_strict_mono P hlt hb2))
  · rfl
  · exact absurd heq.symm (ne_of_lt (rank_strict_mono P hgt hb1))

private lemma card_blocks_mod3 (z k : ℕ) (hz : z % 3 ≠ 0) :
    ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 * (k + 1)) =
        Finset.Icc 1 (2 * k) ∪ {2 * k + 1, 2 * k + 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
        (({2 * k + 1, 2 * k + 2} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih]
    have hlt : z % 3 < 3 := Nat.mod_lt z (by decide)
    interval_cases hzr : z % 3
    · exfalso; omega
    · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rw [pow_mod3_shift2 k 1 z, hzr] at hx; simp at hx
          · rfl
        · rintro rfl; refine ⟨Or.inr rfl, by omega, ?_, Or.inl trivial⟩; rw [pow_mod3_shift2 k 2 z, hzr]; decide
      rw [hf, Finset.card_singleton]
    · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · rw [pow_mod3_shift2 k 2 z, hzr] at hx; simp at hx
        · rintro rfl; refine ⟨Or.inl rfl, by omega, ?_, Or.inl trivial⟩; rw [pow_mod3_shift2 k 1 z, hzr]; decide
      rw [hf, Finset.card_singleton]

private lemma pair_offsets_mod9 (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ r1 r2 : ℕ, 1 ≤ r1 ∧ r1 < r2 ∧ r1 ≤ 4 ∧ 3 ≤ r2 ∧ r2 ≤ 6 ∧
      ∀ k h : ℕ, 0 < h →
        ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) =
        {6 * k + r1, 6 * k + r2} := by
  classical
  have hlt : z % 9 < 9 := Nat.mod_lt z (by decide)
  have hA : ∀ k h r : ℕ, 0 < h →
      ((0 < 6 * k + r ∧ 2 ^ (6 * k + r) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r) * z % 9 ≠ 1)) ↔
       (0 < 6 * k + r ∧ 2 ^ r * (z % 9) % 3 = 1 ∧ 2 ^ r * (z % 9) % 9 ≠ 1)) := by
    intro k h r hh
    rw [pow_mod3_shift6 k r z, pow_mod9_shift6 k r z]
    have hne : h ≠ 0 := by omega
    simp [hne]
  interval_cases hzr : z % 9
  · exfalso; omega
  · refine ⟨2, 4, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨1, 3, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · exfalso; omega
  · refine ⟨2, 6, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨3, 5, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · exfalso; omega
  · refine ⟨4, 6, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨1, 5, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)

private lemma card_blocks_mod9 (z h k : ℕ) (hz : z % 3 ≠ 0) (hh : 0 < h) :
    ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = 2 * k := by
  classical
  obtain ⟨r1, r2, hr1, hr12, _, _, _, hblk⟩ := pair_offsets_mod9 z hz
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (6 * (k + 1)) =
        Finset.Icc 1 (6 * k) ∪ {6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
        (({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hblk k h hh,
      Finset.card_pair (by omega)]
    omega

theorem Conjectures.Collatz.GapRank : (by
  classical
  exact (let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); let R : ℕ → ℕ → ℕ → ℕ := fun h z b => ((Finset.Icc 1 b).filter (A h z)).card; ∀ h z j : ℕ, z % 3 ≠ 0 → 0 < j → (∃! b : ℕ, A h z b ∧ R h z b = j) ∧ (∀ b : ℕ, A h z b → R h z b = j → ((h = 0 → 2 * j ≤ b + 1 ∧ b ≤ 2 * j) ∧ (0 < h → 3 * j ≤ b + 3 ∧ b ≤ 3 * j + 1))))) := by
  classical
  dsimp only
  intro h z j hz hj
  suffices hex : ∃ b0 : ℕ,
      (0 < b0 ∧ 2 ^ b0 * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b0 * z % 9 ≠ 1)) ∧
      ((Finset.Icc 1 b0).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = j ∧
      (h = 0 → 2 * j ≤ b0 + 1 ∧ b0 ≤ 2 * j) ∧
      (0 < h → 3 * j ≤ b0 + 3 ∧ b0 ≤ 3 * j + 1) by
    obtain ⟨b0, hA0, hR0, hbd0, hbd1⟩ := hex
    refine ⟨⟨b0, ⟨hA0, hR0⟩, fun b ⟨hAb, hRb⟩ => rank_unique _ hAb hA0 (hRb.trans hR0.symm)⟩, ?_⟩
    intro b hAb hRb
    have hb : b = b0 := rank_unique _ hAb hA0 (hRb.trans hR0.symm)
    subst hb
    exact ⟨hbd0, hbd1⟩
  by_cases hh0 : h = 0
  · subst hh0
    have hlt : z % 3 < 3 := Nat.mod_lt z (by decide)
    interval_cases hzr : z % 3
    · exfalso; omega
    · refine ⟨2 * j, ?_, card_blocks_mod3 z j (by omega), fun _ => by omega, fun h0 => by omega⟩
      refine ⟨by omega, ?_, Or.inl rfl⟩
      have := pow_mod3_shift2 j 0 z
      simpa [hzr] using this
    · set k : ℕ := j - 1
      have hj_eq : j = k + 1 := by omega
      refine ⟨2 * k + 1, ?_, ?_, fun _ => by omega, fun h0 => by omega⟩
      · refine ⟨by omega, ?_, Or.inl rfl⟩
        have := pow_mod3_shift2 k 1 z
        simpa [hzr] using this
      · have hsplit : Finset.Icc 1 (2 * k + 1) = Finset.Icc 1 (2 * k) ∪ {2 * k + 1} := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
          omega
        have hdisj : Disjoint ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
            (({2 * k + 1} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hx1 hx2
          omega
        have hsing : ({2 * k + 1} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 1} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun hx => hx.1
          · rintro rfl
            refine ⟨rfl, by omega, ?_, Or.inl trivial⟩
            have := pow_mod3_shift2 k 1 z
            simpa [hzr] using this
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
          card_blocks_mod3 z k (by omega), hsing, Finset.card_singleton, hj_eq]
  · have hh : 0 < h := by omega
    obtain ⟨r1, r2, hr1, hr12, hr1_le, hr2_ge, hr2_le, hblk⟩ := pair_offsets_mod9 z hz
    by_cases hodd : j % 2 = 1
    · set k : ℕ := (j - 1) / 2
      have hj_eq : j = 2 * k + 1 := by omega
      have hmem1 : 6 * k + r1 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hA1 : 0 < 6 * k + r1 ∧ 2 ^ (6 * k + r1) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r1) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem1).2
      refine ⟨6 * k + r1, hA1, ?_, fun h0 => by omega, fun _ => by omega⟩
      have hsplit : Finset.Icc 1 (6 * k + r1) = Finset.Icc 1 (6 * k) ∪ Finset.Icc (6 * k + 1) (6 * k + r1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
          ((Finset.Icc (6 * k + 1) (6 * k + r1)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
        omega
      have htail : (Finset.Icc (6 * k + 1) (6 * k + r1)).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {6 * k + r1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hAx⟩
          have hx6 : x ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
              (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
            rw [Finset.mem_filter]
            refine ⟨?_, hAx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hblk k h hh] at hx6
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx6
          omega
        · rintro rfl
          exact ⟨⟨by omega, le_refl _⟩, hA1⟩
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
        card_blocks_mod9 z h k hz hh, htail, Finset.card_singleton, hj_eq]
    · set k : ℕ := (j - 2) / 2
      have hj_eq : j = 2 * k + 2 := by omega
      have hmem1 : 6 * k + r1 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hmem2 : 6 * k + r2 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hA1 : 0 < 6 * k + r1 ∧ 2 ^ (6 * k + r1) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r1) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem1).2
      have hA2 : 0 < 6 * k + r2 ∧ 2 ^ (6 * k + r2) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r2) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem2).2
      refine ⟨6 * k + r2, hA2, ?_, fun h0 => by omega, fun _ => by omega⟩
      have hsplit : Finset.Icc 1 (6 * k + r2) = Finset.Icc 1 (6 * k) ∪ Finset.Icc (6 * k + 1) (6 * k + r2) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
          ((Finset.Icc (6 * k + 1) (6 * k + r2)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
        omega
      have htail : (Finset.Icc (6 * k + 1) (6 * k + r2)).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {6 * k + r1, 6 * k + r2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hAx⟩
          have hx6 : x ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
              (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
            rw [Finset.mem_filter]
            refine ⟨?_, hAx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hblk k h hh] at hx6
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx6
          exact hx6
        · rintro (rfl | rfl)
          · exact ⟨⟨by omega, by omega⟩, hA1⟩
          · exact ⟨⟨by omega, le_refl _⟩, hA2⟩
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
        card_blocks_mod9 z h k hz hh, htail, Finset.card_pair (by omega), hj_eq]
end

-- ReturnUnits
section
namespace Conjectures.Collatz

private lemma lte_four (m : ℕ) :
    ∃ c : ℕ, c % 3 ≠ 0 ∧ 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * c := by
  induction m with
  | zero =>
    exact ⟨1, by decide, by decide⟩
  | succ m ih =>
    rcases ih with ⟨c, hc, heq⟩
    refine ⟨c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3, ?_, ?_⟩
    · have h1 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
      have h2 : 3 ∣ 3 ^ (2 * m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero (2 * m))
      rcases h1 with ⟨r1, hr1⟩
      rcases h2 with ⟨r2, hr2⟩
      have hrewrite :
          c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3 =
            c + 3 * (r1 * c ^ 2 + r2 * c ^ 3) := by
        rw [hr1, hr2]; ring
      rw [hrewrite, Nat.add_mul_mod_self_left]
      exact hc
    · calc
        4 ^ (3 ^ (m + 1)) = (4 ^ (3 ^ m)) ^ 3 := by rw [pow_succ, pow_mul]
        _ = (1 + 3 ^ (m + 1) * c) ^ 3 := by rw [heq]
        _ = 1 + 3 * 3 ^ (m + 1) * c + 3 * (3 ^ (m + 1)) ^ 2 * c ^ 2 +
            (3 ^ (m + 1)) ^ 3 * c ^ 3 := by ring
        _ = 1 + 3 ^ (m + 2) * (c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3) := by
          have ha : 3 * 3 ^ (m + 1) = 3 ^ (m + 2) := by
            rw [pow_succ 3 (m + 1), mul_comm]
          have hb : 3 * (3 ^ (m + 1)) ^ 2 = 3 ^ (m + 2) * 3 ^ (m + 1) := by
            rw [← ha]; ring
          have hc' : (3 ^ (m + 1)) ^ 3 = 3 ^ (m + 2) * 3 ^ (2 * m + 1) := by
            rw [← pow_mul, ← pow_add]
            congr 1; omega
          rw [ha, hb, hc']; ring

private lemma two_pow_q_modEq (k : ℕ) (hk : 0 < k) :
    Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 1))) 1 := by
  rcases lte_four (k - 1) with ⟨c, _, hc⟩
  have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [h1] at hc
  have h2 : 2 ^ (2 * 3 ^ (k - 1)) = 4 ^ (3 ^ (k - 1)) := by
    rw [pow_mul]; rfl
  rw [h2, hc]
  exact Nat.add_mul_mod_self_left 1 (3 ^ k) c

private lemma three_pow_odd (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_odd_mod_three (n : ℕ) (hn : n % 2 = 1) : 2 ^ n % 3 = 2 := by
  have h2 : ∀ r : ℕ, 2 ^ (2 * r) % 3 = 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      have : 2 ^ (2 * (r + 1)) = 2 ^ (2 * r) * 4 := by
        rw [mul_add, pow_add]; rfl
      rw [this, Nat.mul_mod, ih]
  have hsplit : n = 2 * (n / 2) + 1 := by omega
  rw [hsplit, pow_succ, Nat.mul_mod, h2 (n / 2)]

private lemma two_pow_half_not_modEq (k : ℕ) (hk : 0 < k) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ (3 ^ (k - 1))) 1 := by
  intro h
  have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (Nat.ne_of_gt hk)
  have h3 : Nat.ModEq 3 (2 ^ (3 ^ (k - 1))) 1 := h.of_dvd hdvd
  have hmod : 2 ^ (3 ^ (k - 1)) % 3 = 2 := two_pow_odd_mod_three _ (three_pow_odd _)
  change 2 ^ (3 ^ (k - 1)) % 3 = 1 % 3 at h3
  omega

private lemma two_pow_third_not_modEq (k : ℕ) (hk : 2 ≤ k) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 2))) 1 := by
  intro h
  rcases lte_four (k - 2) with ⟨c, hc_mod, hc⟩
  have h1 : k - 2 + 1 = k - 1 := by omega
  rw [h1] at hc
  have h2 : 2 ^ (2 * 3 ^ (k - 2)) = 4 ^ (3 ^ (k - 2)) := by
    rw [pow_mul]; rfl
  rw [h2, hc] at h
  change (1 + 3 ^ (k - 1) * c) % 3 ^ k = 1 % 3 ^ k at h
  have hk_eq : 3 ^ k = 3 ^ (k - 1) * 3 := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  have hpos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  have h1_lt : 1 < 3 ^ k := by
    rw [hk_eq]; omega
  rw [Nat.mod_eq_of_lt h1_lt] at h
  have hdvd : 3 ^ k ∣ 3 ^ (k - 1) * c := by
    have hdiv := Nat.div_add_mod (1 + 3 ^ (k - 1) * c) (3 ^ k)
    rw [h] at hdiv
    refine ⟨(1 + 3 ^ (k - 1) * c) / 3 ^ k, ?_⟩
    omega
  rw [hk_eq] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have h3c : c = 3 * q := Nat.eq_of_mul_eq_mul_left hpos (by rw [hq, mul_assoc])
  omega

private lemma two_pow_mod_modEq {m a b : ℕ}
    (ha : Nat.ModEq m (2 ^ a) 1) (hb : Nat.ModEq m (2 ^ b) 1) :
    Nat.ModEq m (2 ^ (a % b)) 1 := by
  have hbq : Nat.ModEq m (2 ^ (b * (a / b))) 1 := by
    rw [pow_mul]
    simpa using hb.pow (a / b)
  have h1 : Nat.ModEq m (1 * 2 ^ (a % b)) (2 ^ (b * (a / b)) * 2 ^ (a % b)) :=
    hbq.symm.mul_right (2 ^ (a % b))
  rw [one_mul, ← pow_add, Nat.div_add_mod] at h1
  exact h1.trans ha

private lemma two_pow_gcd_modEq {m : ℕ} :
    ∀ b a : ℕ, Nat.ModEq m (2 ^ a) 1 → Nat.ModEq m (2 ^ b) 1 →
      Nat.ModEq m (2 ^ Nat.gcd a b) 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a ha hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    · rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) b hb (two_pow_mod_modEq ha hb)

private lemma coprime_of_not_dvd_two {r : ℕ} (h : ¬ 2 ∣ r) : Nat.Coprime 2 r := by
  have h1 := Nat.gcd_dvd_left 2 r
  have h2 := Nat.gcd_dvd_right 2 r
  have hle : Nat.gcd 2 r ≤ 2 := Nat.le_of_dvd (by decide) h1
  have hpos : 0 < Nat.gcd 2 r := Nat.gcd_pos_of_pos_left r (by decide)
  have hne2 : Nat.gcd 2 r ≠ 2 := fun heq => h (heq ▸ h2)
  show Nat.gcd 2 r = 1
  omega

private lemma coprime_of_not_dvd_three {r : ℕ} (h : ¬ 3 ∣ r) : Nat.Coprime 3 r := by
  have h1 := Nat.gcd_dvd_left 3 r
  have h2 := Nat.gcd_dvd_right 3 r
  have hle : Nat.gcd 3 r ≤ 3 := Nat.le_of_dvd (by decide) h1
  have hpos : 0 < Nat.gcd 3 r := Nat.gcd_pos_of_pos_left r (by decide)
  have hne3 : Nat.gcd 3 r ≠ 3 := fun heq => h (heq ▸ h2)
  have hne2 : Nat.gcd 3 r ≠ 2 := by
    intro heq; rw [heq] at h1; exact absurd h1 (by decide)
  show Nat.gcd 3 r = 1
  omega

private lemma dvd_two_mul_three_pow {m g : ℕ}
    (hdvd : g ∣ 2 * 3 ^ m) (hlt : g < 2 * 3 ^ m) :
    g ∣ 3 ^ m ∨ (1 ≤ m ∧ g ∣ 2 * 3 ^ (m - 1)) := by
  rcases hdvd with ⟨r, hr⟩
  have hpos : 0 < 2 * 3 ^ m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hr2 : 2 ≤ r := by
    by_contra hlt2
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl <;> omega
  by_cases h2 : 2 ∣ r
  · left
    rcases h2 with ⟨r', rfl⟩
    refine ⟨r', ?_⟩
    linarith
  · right
    have hr_dvd : r ∣ 2 * 3 ^ m := ⟨g, by rw [hr, mul_comm]⟩
    have hcop2 : Nat.Coprime r 2 := (coprime_of_not_dvd_two h2).symm
    have hr_dvd3m : r ∣ 3 ^ m := hcop2.dvd_of_dvd_mul_left hr_dvd
    have hm : 1 ≤ m := by
      by_contra hm0
      have hm' : m = 0 := by omega
      subst hm'
      have : r ≤ 1 := Nat.le_of_dvd (by decide) hr_dvd3m
      omega
    have h3 : 3 ∣ r := by
      by_contra h3
      have hcop3m : Nat.Coprime (3 ^ m) r := (coprime_of_not_dvd_three h3).pow_left m
      have hr1 : r ∣ 1 := by
        have := Nat.dvd_gcd hr_dvd3m (dvd_refl r)
        rwa [hcop3m.gcd_eq_one] at this
      have : r ≤ 1 := Nat.le_of_dvd (by decide) hr1
      omega
    rcases h3 with ⟨r', rfl⟩
    refine ⟨hm, r', ?_⟩
    have hm_eq : 3 ^ m = 3 * 3 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hm_eq] at hr
    linarith

private lemma two_pow_not_modEq_one_of_lt {k d : ℕ} (hk : 0 < k)
    (hd0 : 0 < d) (hd : d < 2 * 3 ^ (k - 1)) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ d) 1 := by
  intro h
  set g := Nat.gcd d (2 * 3 ^ (k - 1))
  have hg_mod : Nat.ModEq (3 ^ k) (2 ^ g) 1 :=
    two_pow_gcd_modEq (2 * 3 ^ (k - 1)) d h (two_pow_q_modEq k hk)
  have hg_dvd : g ∣ 2 * 3 ^ (k - 1) := Nat.gcd_dvd_right d _
  have hg_le : g ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d _)
  have hg_lt : g < 2 * 3 ^ (k - 1) := lt_of_le_of_lt hg_le hd
  rcases dvd_two_mul_three_pow hg_dvd hg_lt with ⟨t, ht⟩ | ⟨hm1, ⟨t, ht⟩⟩
  · have hhalf : Nat.ModEq (3 ^ k) (2 ^ (3 ^ (k - 1))) 1 := by
      rw [ht, pow_mul]
      simpa using hg_mod.pow t
    exact two_pow_half_not_modEq k hk hhalf
  · have hk2 : 2 ≤ k := by omega
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at ht
    have hthird : Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 2))) 1 := by
      rw [ht, pow_mul]
      simpa using hg_mod.pow t
    exact two_pow_third_not_modEq k hk2 hthird

private lemma two_pow_inj_on_range {k a b : ℕ} (hk : 0 < k)
    (ha : a < 2 * 3 ^ (k - 1)) (hb : b < 2 * 3 ^ (k - 1))
    (heq : Nat.ModEq (3 ^ k) (2 ^ a) (2 ^ b)) : a = b := by
  set q := 2 * 3 ^ (k - 1)
  have hstep : ∀ x y : ℕ, x < q → y < q → x ≤ y →
      Nat.ModEq (3 ^ k) (2 ^ x) (2 ^ y) → x = y := by
    intro x y hx hy hxy hmod
    by_contra hne
    have hlt : x < y := lt_of_le_of_ne hxy hne
    have hqmod : Nat.ModEq (3 ^ k) (2 ^ q) 1 := two_pow_q_modEq k hk
    have h1 : Nat.ModEq (3 ^ k) (2 ^ (q - x) * 2 ^ x) (2 ^ (q - x) * 2 ^ y) :=
      hmod.mul_left (2 ^ (q - x))
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hx)] at h1
    have hexp : q - x + y = q + (y - x) := by omega
    rw [← pow_add, hexp, pow_add] at h1
    have h2 : Nat.ModEq (3 ^ k) (2 ^ q * 2 ^ (y - x)) (1 * 2 ^ (y - x)) :=
      hqmod.mul_right (2 ^ (y - x))
    rw [one_mul] at h2
    have h3 : Nat.ModEq (3 ^ k) (2 ^ (y - x)) 1 :=
      (hqmod.symm.trans (h1.trans h2)).symm
    exact two_pow_not_modEq_one_of_lt hk (by omega) (by omega) h3
  rcases le_total a b with hab | hba
  · exact hstep a b ha hb hab heq
  · exact (hstep b a hb ha hba heq.symm).symm

private lemma two_pow_mod_three_ne_zero (a : ℕ) : 2 ^ a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

private lemma card_filter_mod_three_ne_zero (m : ℕ) :
    ((Finset.range (3 * m)).filter (fun r => r % 3 ≠ 0)).card = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [hsplit, Finset.range_add_one, Finset.range_add_one, Finset.range_add_one]
    have h0 : (3 * m) % 3 = 0 := by omega
    simp [Finset.filter_insert, h0, ih]
    omega

end Conjectures.Collatz

theorem Conjectures.Collatz.ReturnUnits : (by
  classical
  exact (let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k u : ℕ, 0 < k → u % 3 ≠ 0 → ∃ a : ℕ, a < q k ∧ ∀ t : ℕ, (Nat.ModEq (3 ^ k) (2 ^ t) u ↔ t % (q k) = a))) := by
  dsimp only
  intro k u hk hu
  set q := 2 * 3 ^ (k - 1)
  set f : ℕ → ℕ := fun a => 2 ^ a % 3 ^ k
  set U := (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (Nat.ne_of_gt hk)
  have hsub : (Finset.range q).image f ⊆ U := by
    intro r hr
    rcases Finset.mem_image.1 hr with ⟨a, _, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    exact Conjectures.Collatz.two_pow_mod_three_ne_zero a
  have hinj : Set.InjOn f (Finset.range q) := by
    intro a ha b hb hab
    exact Conjectures.Collatz.two_pow_inj_on_range hk
      (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  have hcard_img : ((Finset.range q).image f).card = q := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard_U : U.card = q := by
    have hk_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    dsimp only [U]
    rw [hk_eq]
    exact Conjectures.Collatz.card_filter_mod_three_ne_zero (3 ^ (k - 1))
  have heq_set : (Finset.range q).image f = U :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_U])
  have hu_mem : u % 3 ^ k ∈ U := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    exact hu
  rw [← heq_set] at hu_mem
  rcases Finset.mem_image.1 hu_mem with ⟨a, ha_mem, ha_eq⟩
  have ha_lt : a < q := Finset.mem_range.1 ha_mem
  have ha_mod : Nat.ModEq (3 ^ k) (2 ^ a) u := ha_eq
  refine ⟨a, ha_lt, fun t => ?_⟩
  have hq_pos : 0 < q := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have ht_mod : Nat.ModEq (3 ^ k) (2 ^ t) (2 ^ (t % q)) := by
    have hdiv : q * (t / q) + t % q = t := Nat.div_add_mod t q
    have hqpow : Nat.ModEq (3 ^ k) (2 ^ (q * (t / q))) 1 := by
      rw [pow_mul]
      simpa using (Conjectures.Collatz.two_pow_q_modEq k hk).pow (t / q)
    have hmul : Nat.ModEq (3 ^ k) (2 ^ (q * (t / q)) * 2 ^ (t % q)) (1 * 2 ^ (t % q)) :=
      hqpow.mul_right (2 ^ (t % q))
    rw [← pow_add, hdiv, one_mul] at hmul
    exact hmul
  constructor
  · intro h
    have hta : Nat.ModEq (3 ^ k) (2 ^ (t % q)) (2 ^ a) :=
      (ht_mod.symm.trans h).trans ha_mod.symm
    exact Conjectures.Collatz.two_pow_inj_on_range hk (Nat.mod_lt t hq_pos) ha_lt hta
  · intro h
    rw [h] at ht_mod
    exact ht_mod.trans ha_mod
end

-- FourthFibreDecay
section
-- The definitions, inverse recursion, product and last-gap estimates
-- adapt @wcwishson's verified FourthCutLift, in goldbach-proofs PR 14705:
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/Collatz/FourthCutLift

open Finset
open scoped Classical

namespace FourthLift
def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2
def R (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
def K (n x : ℕ) := ((range n).filter (fun i => R i x % 2 = 1)).card
abbrev ok (h z b : ℕ) := 0 < b ∧ 2^b*z % 3 = 1 ∧ (h = 0 ∨ 2^b*z % 9 ≠ 1)
def D (z b : ℕ) := (2^b*z-1)/3

lemma next (n x : ℕ) : R (n+1) x = T (R n x) := rfl

lemma visits (n x : ℕ) : K (n+1) x = K n x + if R n x % 2 = 1 then 1 else 0 := by
  unfold K
  rw [range_add_one,filter_insert]
  split <;> simp_all

lemma small (n x : ℕ) : x ≤ 2^n * R n x := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [pow_succ,mul_assoc,next]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    unfold T
    split <;> omega

lemma indiv (n x : ℕ) (hx : 0 < K n x) : R n x % 3 ≠ 0 := by
  induction n with
  | zero => simp [K] at hx
  | succ n ih =>
    rw [visits] at hx
    rw [next]
    unfold T
    split
    · have e : 0 < K n x := by split at hx <;> omega
      have := ih e
      omega
    · omega

def fiber (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :=
  (Icc 1 (2^n*z)).filter (fun x => P x ∧ K n x = k ∧ R n x = z)

lemma mem {P : ℕ → Prop} [DecidablePred P] {x k n z : ℕ} :
    x ∈ fiber P k n z ↔ 0 < x ∧ P x ∧ K n x = k ∧ R n x = z := by
  rw [fiber,mem_filter,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hx,hp,hk,rfl⟩
    exact ⟨⟨hx,small n x⟩,hp,hk,rfl⟩

def size (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) := (fiber P k n z).card

lemma split_size (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :
    size P (k+1) (n+1) z =
      (if ok k z 1 then size P k n (D z 1) else 0) + size P (k+1) n (2*z) := by
  let L := if ok k z 1 then fiber P k n (D z 1) else ∅
  let E := fiber P (k+1) n (2*z)
  have elm (x : ℕ) : x ∈ L ↔ ok k z 1 ∧ 0 < x ∧ P x ∧ K n x = k ∧ R n x = D z 1 := by
    unfold L
    split
    · rename_i h
      rw [mem,and_iff_right h]
    · rename_i h
      simp only [h, false_and, notMem_empty,iff_self]
  have disj : Disjoint L E := by
    refine disjoint_left.mpr (fun {x} hl he => ?_)
    have := (elm x).mp hl
    have := mem.mp he
    omega
  have decomp : fiber P (k+1) (n+1) z = L ∪ E := by
    ext x
    rw [mem_union,elm,mem,visits,next]
    change _ ↔ _ ∨ x ∈ fiber P (k+1) n (2*z)
    rw [mem]
    simp only [T,D,ok,pow_one]
    have := indiv n x
    split_ifs <;> grind
  unfold size
  rw [decomp,card_union_of_disjoint disj]
  unfold L E
  split <;> simp

lemma tails (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :
    size P (k+1) n z =
      ∑ b ∈ Icc 1 n, if ok k z b then size P k (n-b) (D z b) else 0 := by
  induction n generalizing z with
  | zero => simp [size,fiber,K]
  | succ n ih =>
    rw [split_size,ih,show Icc 1 (n+1) = insert 1 ((Icc 1 n).image (fun b => b+1)) by
      ext b
      simp only [mem_Icc,mem_insert,mem_image]
      constructor
      · rintro ⟨h,h'⟩
        by_cases e : b = 1
        · exact .inl e
        · exact .inr ⟨b-1,by omega,by omega⟩
      · rintro (rfl|⟨a,ha,rfl⟩) <;> omega,
      sum_insert (by simp), Nat.add_sub_cancel, sum_image (by intro a _ b _ e; exact Nat.succ.inj e)]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have : 0 < b := (mem_Icc.mp hb).1
    simp [ok,D,pow_succ,mul_assoc,this]


/-- The step and last-gap decomposition above are adapted from GapLast. -/
def q (a : ℕ) := 2 * 3 ^ (a - 1)

def S (i u : ℕ) := fun w : ℕ => w % 3^i = u

end FourthLift

namespace FourthLift
def I (n : ℕ) := Ico (2^n) (2^(n+1) : ℕ)
def tag (n x : ℕ) := (K n x, R n (x % 2^n))
def subjects (n y : ℕ) := (I (2*n)).filter fun x => R (2*n) x = y
def row (n y i : ℕ) := (subjects n y).filter fun x => K n x = i
def wt (i : ℕ) := if i = 0 then 1 else q i
def top (n k : ℕ) := (n + 3*k).choose k
def low (n k : ℕ) := (n - 3*k).choose k
def entries (n y i u : ℕ) := ((row n y i).filter fun x => R n (x % 2^n) = u).card
end FourthLift

namespace FourthLift
open Finset

lemma shift (n x a : ℕ) :
    K n (x + 2^n * a) = K n x ∧
    R n (x + 2^n * a) = R n x + 3^(K n x) * a := by
  have h := Conjectures.Collatz.ReturnShift n x a
  exact ⟨congrArg card h.1, h.2⟩

lemma block (n h x : ℕ) :
    R (n+h) x = R h (R n x) ∧ K (n+h) x = K n x + K h (R n x) := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    rw [← Nat.add_assoc, visits, next, ih.1, ih.2, visits, next, Nat.add_assoc]
    exact ⟨rfl, rfl⟩

lemma divide_shift (n x : ℕ) :
    K n x = K n (x % 2^n) ∧
    R n x = R n (x % 2^n) + 3^(K n (x % 2^n)) * (x/2^n) := by
  have hs := shift n (x % 2^n) (x/2^n)
  rw [Nat.mod_add_div] at hs
  exact hs


theorem quotient (n x : ℕ) : R n x / 3^(K n x) = x / 2^n :=
  Conjectures.Collatz.ReturnQuotient n x

theorem label (n x : ℕ) : R n (x % 2^n) = R n x % 3^(K n x) := by
  obtain ⟨a,b⟩ := divide_shift n x
  have e := Nat.mod_add_div (R n x) (3^(K n x))
  rw [quotient] at e
  rw [← a] at b
  exact Nat.add_right_cancel (b.symm.trans e.symm)

theorem pos {n x : ℕ} (hx : 0 < x) : 0 < R n x :=
  Nat.pos_of_mul_pos_left (lt_of_lt_of_le hx (small n x))

end FourthLift

namespace FourthLift
open Finset
open scoped Classical

namespace LocalBoxes
/- The discrete summation, rank and binomial lemmas below are adapted from
Goldbach Proofs, GapCount in Conjectures.Collatz.GapBoxes:
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Collatz/GapBoxes.lean
We use the common margin 3, and apply the estimates to the actual fibers
from FourthLift.tails. For a unit initial point all gap widths are 3. -/

private def diff (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | j+1 => f (j+1) - f j

private lemma pieces {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    ∑ j ∈ range (m+1), diff f j = f m := by
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [sum_range_succ,ih,diff,Nat.add_sub_of_le (hf (Nat.le_succ _))]

/-- Discrete integration by parts with nonnegative increments. -/
private lemma expand {f : ℕ → ℕ} (hf : Monotone f) (P : ℕ → Prop)
    [DecidablePred P] (n : ℕ) :
    ∑ b ∈ (Icc 1 n).filter P, f (n-b) =
    ∑ j ∈ range n, ((Icc 1 (n-j)).filter P).card * diff f j := by
  have hx (b : ℕ) (hb : b ∈ (Icc 1 n).filter P) :
      f (n-b) = ∑ j ∈ range n, if b ≤ n-j then diff f j else 0 := by
    obtain ⟨hb1,hbn⟩ := mem_Icc.mp (mem_filter.mp hb).1
    rw [← sum_filter,show (range n).filter (fun j => b ≤ n-j) = range (n-b+1) by
      ext j; simp; omega,pieces hf]
  rw [sum_congr rfl hx, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, show ((Icc 1 n).filter P).filter (fun b => b ≤ n-j) =
      (Icc 1 (n-j)).filter P by
        ext b
        simp only [mem_filter,mem_Icc]
        grind, sum_const,nsmul_eq_mul,Nat.cast_id]

private lemma full {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range n, f i = ∑ i ∈ range n, (n-i)*diff f i := by
  have e := expand hf (fun _ => True) n
  simp only [filter_true,Nat.card_Icc,Nat.add_sub_cancel] at e
  rw [← e]
  refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range,mem_Icc]; intros; first | omega | congr 1; omega

/-- Prefix discrepancy of size a translates to horizontal error a for every
nondecreasing convolution kernel. No independence of successive gaps is needed. -/
private lemma sandwich {P : ℕ → Prop} [DecidablePred P] {w a : ℕ}
    (bound : ∀ m, m-a ≤ w*((Icc 1 m).filter P).card ∧ w*((Icc 1 m).filter P).card ≤ m+a)
    {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range (n-a), f i ≤ w*(∑ b ∈ (Icc 1 n).filter P, f (n-b)) ∧
      w*(∑ b ∈ (Icc 1 n).filter P, f (n-b)) ≤ ∑ i ∈ range (n+a), f i := by
  rw [full hf, full hf, expand hf P, mul_sum]
  simp_rw [← mul_assoc]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.sub_le n a)))
    refine sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
    exact (show n-a-i = n-i-a by omega) ▸ (bound (n-i)).1
  · apply le_trans _ (sum_le_sum_of_subset (range_mono (Nat.le_add_right n a)))
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    have := mem_range.mp hi
    exact (bound (n-i)).2.trans (by omega)

private def width (h : ℕ) := if h = 0 then 2 else 3
private def margin (_h : ℕ) := 3

private lemma rank_bound (h z : ℕ) (hz : z % 3 ≠ 0) (m : ℕ) :
    m-margin h ≤ width h * ((Icc 1 m).filter (ok h z)).card ∧
    width h * ((Icc 1 m).filter (ok h z)).card ≤ m+margin h := by
  let S (u : ℕ) := (Icc 1 u).filter (ok h z)
  let r := (S m).card
  have mono {u v : ℕ} (huv : u ≤ v) : S u ⊆ S v := by
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl huv)
  have rank (j : ℕ) (hj : 0 < j) : ∃ b, ok h z b ∧ (S b).card = j ∧
      width h*j ≤ b+margin h ∧ b+width h ≤ width h*j+margin h+1 := by
    obtain ⟨ex,bd⟩ := Conjectures.Collatz.GapRank h z j hz hj
    obtain ⟨b,⟨ab,rb⟩,_⟩ := ex
    refine ⟨b,ab,rb,?_⟩
    obtain ⟨lo,hi⟩ := bd b ab rb
    unfold width margin
    by_cases e : h = 0
    · simp only [e, ite_true]; have := lo e; omega
    · simp only [ite_eq_right e]; have := hi (by omega); omega
  change m-margin h ≤ width h*r ∧ width h*r ≤ m+margin h
  constructor
  · obtain ⟨b,_,rb,_,hi⟩ := rank (r+1) (by omega)
    have lt : m < b := by
      by_contra! small
      have : (S b).card ≤ r := card_le_card (mono small)
      omega
    rw [Nat.mul_succ] at hi
    omega
  · by_cases z0 : r = 0
    · simp [z0]
    obtain ⟨b,ab,rb,lo,_⟩ := rank r (by omega)
    have le : b ≤ m := by
      by_contra! lt
      have same : S m = S b := eq_of_subset_of_card_le (mono lt.le) rb.le
      have : b ∈ S m := same.symm ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨ab.1,le_rfl⟩,ab⟩
      exact lt.not_ge (mem_Icc.mp (mem_filter.mp this).1).2
    omega

private lemma low_sum (h a n : ℕ) (ha : h = 0 → a = 0) :
    ∑ i ∈ range n, (i-a).choose h = (n-a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases a' : a ≤ n
    · rw [show n+1-a = n-a+1 by omega, Nat.choose_succ_succ,add_comm]
    · have h0 : 0 < h := by by_contra! bad; have := ha (by omega); omega
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ a),
        Nat.sub_eq_zero_of_le (by omega : n+1 ≤ a),Nat.choose_eq_zero_of_lt h0,add_zero]

private lemma high_sum (h a n : ℕ) :
    ∑ i ∈ range n, (i+a).choose h ≤ (n+a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show n+1+a = n+a+1 by omega, Nat.choose_succ_succ, add_comm]
    exact Nat.add_le_add_left ih _


private lemma bounds (h k n y : ℕ) (hy : y % 3 ≠ 0) (F : ℕ → ℕ)
    (hi : ∀ b ∈ (Icc 1 n).filter (ok h y), low (n-b) k ≤ F b ∧ F b ≤ top (n-b) k) :
    low n (k+1) ≤ width h * (∑ b ∈ (Icc 1 n).filter (ok h y), F b) ∧
    width h * (∑ b ∈ (Icc 1 n).filter (ok h y), F b) ≤ top n (k+1) := by
  constructor
  · have L := (sandwich (rank_bound h y hy) (f := fun t => (t-3*k).choose k)
        (fun _ _ e => Nat.choose_le_choose _ (Nat.sub_le_sub_right e _)) n).1
    rw [low_sum _ _ _ (by intro e; subst k; rfl),
      show n-margin h-3*k = n-3*(k+1) by unfold margin; omega] at L
    exact L.trans (Nat.mul_le_mul_left _ (sum_le_sum fun b hb => (hi b hb).1))
  · have U := (sandwich (rank_bound h y hy) (f := fun t => (t+3*k).choose k)
        (fun _ _ e => Nat.choose_le_choose _ (by omega)) n).2
    have e := U.trans (high_sum k (3*k) _)
    rw [show n+margin h+3*k = n+3*(k+1) by unfold margin; omega] at e
    exact le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun b hb => (hi b hb).2)) e

private lemma evenOnly (n x z : ℕ) : K n x = 0 ∧ R n x = z ↔ x = 2^n*z := by
  induction n generalizing z with
  | zero => rw [show K 0 x = 0 from rfl, show R 0 x = x from rfl, pow_zero, one_mul, and_iff_right rfl]
  | succ n ih =>
    rw [visits, next, pow_succ, mul_assoc, ← ih (2*z), T]
    by_cases he : R n x % 2 = 0
    · rw [ite_eq_left he, ite_eq_right (by omega : R n x % 2 ≠ 1), add_zero]
      exact and_congr_right fun _ => by omega
    · rw [ite_eq_right he, ite_eq_left (by omega : R n x % 2 = 1)]
      constructor
      · intro h; have := h.1; omega
      · intro h; have := h.2; omega

private lemma allEven (P : ℕ → Prop) [DecidablePred P] (n z : ℕ)
    (hz : 0 < z) (hp : P (2^n*z)) : size P 0 n z = 1 := by
  have e : fiber P 0 n z = {2^n*z} := by
    ext x
    rw [mem, evenOnly, mem_singleton]
    exact ⟨fun hx => hx.2.2, fun hx => hx.symm ▸
      (show 0 < 2^n*z ∧ P (2^n*z) ∧ 2^n*z = 2^n*z from ⟨by positivity,hp,rfl⟩)⟩
  rw [size, e, card_singleton]

private lemma positiveD {h z b : ℕ} (hz : 0 < z) (a : ok h z b) : 0 < D z b := by
  have e : 2 ≤ 2^b*z := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) a.1).trans
    (Nat.le_mul_of_pos_right _ hz)
  have := a.2.1
  unfold D
  omega

private lemma unitD {h z b : ℕ} (ph : 0 < h) (a : ok h z b) : D z b % 3 ≠ 0 := by
  have u := a.2.1
  have v := a.2.2.resolve_left ph.ne'
  unfold D
  omega

private lemma wt_step (k : ℕ) : wt (k+1) = width k * wt k := by
  cases k with
  | zero => rfl
  | succ k => simp [wt,q,width,pow_succ]; ring

private lemma fullBox (n k y : ℕ) (hz : 0 < y) (hy : 0 < k → y % 3 ≠ 0) :
    low n k ≤ wt k * size (fun _ => True) k n y ∧
    wt k * size (fun _ => True) k n y ≤ top n k := by
  induction k generalizing n y with
  | zero =>
    rw [allEven _ n y hz trivial]
    simp [low,top,wt]
  | succ k ih =>
    rw [wt_step, mul_assoc, tails, ← sum_filter, mul_sum _ _ (wt k)]
    refine bounds k k n y (hy (Nat.succ_pos _)) _ ?_
    intro b hb
    have ha := (mem_filter.mp hb).2
    exact ih (n-b) (D y b) (positiveD hz ha) (fun h => unitD h ha)

private lemma noEven (n z : ℕ) (hz : z % 3 = 0) :
    size (fun x => x % 3 ≠ 0) 0 n z = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro x hx
  rw [mem,evenOnly] at hx
  exact hx.2.1 (by rw [hx.2.2, Nat.mul_mod, hz, mul_zero]; rfl)

private lemma restrictedStep (k n y : ℕ) :
    size (fun x => x % 3 ≠ 0) (k+1) n y =
      ∑ b ∈ (Icc 1 n).filter (ok 1 y), size (fun x => x % 3 ≠ 0) k (n-b) (D y b) := by
  rw [tails, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases a : ok 1 y b
  · have h : ok k y b := ⟨a.1,a.2.1,Or.inr (a.2.2.resolve_left (by decide))⟩
    rw [ite_eq_left a, ite_eq_left h]
  · rw [ite_eq_right a]
    split
    next h =>
      have hm := h.2.1
      have hn : 2^b*y % 9 = 1 := by
        by_contra e
        exact a ⟨h.1,hm,Or.inr e⟩
      have ek := h.2.2.resolve_right (not_not.mpr hn)
      rw [ek]
      exact noEven _ _ (by unfold D; omega)
    next => rfl

private lemma unitsBox (n k y : ℕ) (hy : y % 3 ≠ 0) :
    low n k ≤ 3^k * size (fun x => x % 3 ≠ 0) k n y ∧
    3^k * size (fun x => x % 3 ≠ 0) k n y ≤ top n k := by
  induction k generalizing n y with
  | zero =>
    have hp : (2^n*y) % 3 ≠ 0 := by
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ',mul_assoc]; omega
    rw [allEven _ n y (by omega) hp]
    simp [low,top]
  | succ k ih =>
    rw [pow_succ' 3 k, mul_assoc, restrictedStep, mul_sum _ _ (3^k)]
    refine bounds 1 k n y hy _ ?_
    intro b hb
    exact ih (n-b) (D y b) (unitD (by decide : 0 < 1) (mem_filter.mp hb).2)

end LocalBoxes

theorem ordinary (n k y : ℕ) (hy : y % 3 ≠ 0) :
    low n k ≤ wt k * size (fun _ => True) k n y ∧
    wt k * size (fun _ => True) k n y ≤ top n k :=
  LocalBoxes.fullBox n k y (by omega) (fun _ => hy)

theorem restricted (n k y : ℕ) (hy : y % 3 ≠ 0) :
    low n k ≤ 3^k * size (fun x => x % 3 ≠ 0) k n y ∧
    3^k * size (fun x => x % 3 ≠ 0) k n y ≤ top n k :=
  LocalBoxes.unitsBox n k y hy

end FourthLift



open Finset
open scoped Classical

namespace FourthLift

private lemma all_even (x n : ℕ) (hk : K n x = 0) : 2^n * R n x = x := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [visits] at hk
    have he : R n x % 2 = 0 := by split at hk <;> omega
    have step : 2 * R (n+1) x = R n x := by
      rw [next, T, ite_eq_left he]
      omega
    rw [pow_succ, mul_assoc, step, ih (by omega)]

private lemma one_odd (x n : ℕ) (hk : K n x = 1) :
    ∃ e < n, 2^n * R n x = 3*x + 2^e := by
  induction n with
  | zero => simp [K] at hk
  | succ n ih =>
    rw [visits] at hk
    rw [pow_succ, mul_assoc]
    by_cases he : R n x % 2 = 1
    · rw [ite_eq_left he] at hk
      have step : 2 * R (n+1) x = 3 * R n x + 1 := by
        rw [next, T, ite_eq_right (by omega)]
        omega
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      rw [step, mul_add, mul_left_comm, all_even x n (by omega), mul_one]
    · rw [ite_eq_right he] at hk
      have step : 2 * R (n+1) x = R n x := by
        rw [next, T, ite_eq_left (by omega)]
        omega
      obtain ⟨e, h, eq⟩ := ih (by omega)
      exact ⟨e, Nat.lt_succ_of_lt h, by rw [step, eq]⟩

/-- With one odd input, its position is fixed modulo the order of two.
The quotient of that position by the order therefore distinguishes the starts. -/
theorem last_bound (i u n z : ℕ) (hi : 0 < i) :
    q (i+1) * size (S i u) 1 n z ≤ n + q (i+1) := by
  let e (x : ℕ) := Nat.log 2 (2^n * z - 3*x)
  have data {x : ℕ} (hx : x ∈ fiber (S i u) 1 n z) :
      e x < n ∧ 2^n * z = 3*x + 2^(e x) := by
    obtain ⟨_, _, hk, hz⟩ := mem.mp hx
    obtain ⟨j, hj, eq⟩ := one_odd x n hk
    rw [hz] at eq
    have ex : e x = j := by
      unfold e
      rw [eq, Nat.add_sub_cancel_left, Nat.log_pow (by decide)]
    rw [ex]
    exact ⟨hj, eq⟩
  have bound : size (S i u) 1 n z ≤ n / q (i+1) + 1 := by
    apply le_trans _ (card_range _).le
    refine card_le_card_of_injOn (fun x => e x / q (i+1)) ?_ ?_
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (data hx).1.le))
    · intro x hx y hy hdiv
      have hxy : x ≡ y [MOD 3^i] := (mem.mp hx).2.1.trans (mem.mp hy).2.1.symm
      have hpow : 2^(e x) ≡ 2^(e y) [MOD 3^(i+1)] := by
        rw [pow_succ']
        apply (hxy.mul_left' 3).add_left_cancel
        rw [← (data hx).2, ← (data hy).2]
      have unit : 2^(e y) % 3 ≠ 0 := by
        intro h
        have h' : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h)
        exact (by decide : ¬ (3 : ℕ) ∣ 2) h'
      obtain ⟨a, _, ha⟩ := Conjectures.Collatz.ReturnUnits (i+1) (2^(e y))
        (Nat.lt_succ_of_lt hi) unit
      have he : e x = e y := (Nat.modEq_iff_eq_of_div_eq hdiv).mp
        (((ha (e x)).mp hpow).trans ((ha (e y)).mp Nat.ModEq.rfl).symm)
      have h := (data hx).2
      rw [he, (data hy).2] at h
      omega
  apply le_trans (Nat.mul_le_mul_left _ bound)
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le n _) _

end FourthLift



open Finset
open scoped Classical

namespace FourthLift

/- The summation by parts and binomial summation lemmas are adapted from
   Conjectures.Collatz.GapBoxes. Only the upper estimate is needed here. -/
private def diff (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | j+1 => f (j+1) - f j

private lemma pieces {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    ∑ j ∈ range (m+1), diff f j = f m := by
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [sum_range_succ,ih,diff,Nat.add_sub_of_le (hf (Nat.le_succ _))]

/-- Discrete integration by parts with nonnegative increments. -/
private lemma expand {f : ℕ → ℕ} (hf : Monotone f) (P : ℕ → Prop)
    [DecidablePred P] (n : ℕ) :
    ∑ b ∈ (Icc 1 n).filter P, f (n-b) =
    ∑ j ∈ range n, ((Icc 1 (n-j)).filter P).card * diff f j := by
  have hx (b : ℕ) (hb : b ∈ (Icc 1 n).filter P) :
      f (n-b) = ∑ j ∈ range n, if b ≤ n-j then diff f j else 0 := by
    obtain ⟨hb1,hbn⟩ := mem_Icc.mp (mem_filter.mp hb).1
    rw [← sum_filter,show (range n).filter (fun j => b ≤ n-j) = range (n-b+1) by
      ext j; simp; omega,pieces hf]
  rw [sum_congr rfl hx, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, show ((Icc 1 n).filter P).filter (fun b => b ≤ n-j) =
      (Icc 1 (n-j)).filter P by
        ext b
        simp only [mem_filter,mem_Icc]
        grind, sum_const,nsmul_eq_mul,Nat.cast_id]

private lemma full {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range n, f i = ∑ i ∈ range n, (n-i)*diff f i := by
  have e := expand hf (fun _ => True) n
  simp only [filter_true,Nat.card_Icc,Nat.add_sub_cancel] at e
  rw [← e]
  refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range,mem_Icc]; intros; first | omega | congr 1; omega

private lemma prefix_bound {k : ℕ} (hk : 0 < k) (z m : ℕ) :
    3 * ((Icc 1 m).filter (ok k z)).card ≤ m+3 := by
  let A := (Icc 1 m).filter (ok k z)
  change 3 * A.card ≤ m+3
  by_cases hA : A.Nonempty
  · let b := A.max' hA
    have hb : b ∈ A := max'_mem A hA
    obtain ⟨hb',ha⟩ := mem_filter.mp hb
    have le := (mem_Icc.mp hb').2
    have hz : z % 3 ≠ 0 := by
      intro h
      have he := ha.2.1
      rw [Nat.mul_mod, h, mul_zero] at he
      contradiction
    have eq : (Icc 1 b).filter (ok k z) = A := by
      refine Subset.antisymm (filter_subset_filter _ (Icc_subset_Icc le_rfl le)) ?_
      intro j hj
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩, (mem_filter.mp hj).2⟩
    have rank := (Conjectures.Collatz.GapRank k z A.card hz (card_pos.mpr hA)).2
      b ha (congrArg card eq)
    exact (rank.2 hk).1.trans (Nat.add_le_add_right le _)
  · rw [not_nonempty_iff_eq_empty.mp hA]
    simp

private lemma convolve {k : ℕ} (hk : 0 < k) (z n : ℕ)
    {f : ℕ → ℕ} (hf : Monotone f) :
    3 * (∑ b ∈ (Icc 1 n).filter (ok k z), f (n-b)) ≤ ∑ t ∈ range (n+3), f t := by
  rw [full hf, expand hf, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.le_add_right n 3)))
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have := mem_range.mp hj
  exact (prefix_bound hk z (n-j)).trans (by omega)

private lemma high_sum (h a n : ℕ) :
    ∑ i ∈ range n, (i+a).choose h ≤ (n+a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show n+1+a = n+a+1 by omega, Nat.choose_succ_succ, add_comm]
    exact Nat.add_le_add_left ih _

/-- Iterate the last-gap decomposition, including the boundary contribution
from the one-visit estimate at each stage. -/
theorem suffix_bound (i u n k z : ℕ) (hk : 0 < k)
    (hbase : ∀ a b : ℕ, q (i+1) * size (S i u) 1 a b ≤ a + q (i+1)) :
    3^(k-1) * q (i+1) * size (S i u) k n z ≤
      Nat.choose (n+3*k) k + q (i+1) * Nat.choose (n+3*k) (k-1) := by
  induction k, hk using Nat.le_induction generalizing n z with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.choose_one_right,
      Nat.choose_zero_right]
    exact (hbase n z).trans (by omega)
  | succ k hk ih =>
    let f (t : ℕ) := (t+3*k).choose k + q (i+1) * (t+3*k).choose (k-1)
    have hf : Monotone f := by
      intro x y hxy
      have h := Nat.add_le_add_right hxy (3*k)
      exact Nat.add_le_add (Nat.choose_le_choose _ h)
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h))
    calc
      _ = 3 * (∑ b ∈ (Icc 1 n).filter (ok k z),
          3^(k-1) * q (i+1) * size (S i u) k (n-b) (D z b)) := by
        rw [tails, ← sum_filter, ← mul_sum,
          show k+1-1 = k-1+1 by omega, pow_succ']
        simp only [mul_assoc]
      _ ≤ 3 * (∑ b ∈ (Icc 1 n).filter (ok k z), f (n-b)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun b _ => ih (n-b) (D z b))
      _ ≤ ∑ t ∈ range (n+3), f t := convolve hk z n hf
      _ ≤ _ := by
        unfold f
        rw [sum_add_distrib, ← mul_sum]
        have h := Nat.add_le_add (high_sum k (3*k) (n+3))
          (Nat.mul_le_mul_left (q (i+1)) (high_sum (k-1) (3*k) (n+3)))
        rw [show n+3+3*k = n+3*(k+1) by omega,show k-1+1 = k+1-1 by omega] at h
        exact h

end FourthLift

namespace FourthLift
open Finset
open scoped Classical

private theorem byMiddle {n i j y : ℕ}
    (hf : subjects n y = fiber (fun _ => True) (i+j) (2*n) y)
    (P : ℕ → Prop) [DecidablePred P] :
    ((row n y i).filter fun x => P (R n x)).card =
      ∑ z ∈ fiber P j n y, size (fun _ => True) i n z := by
  let A := (row n y i).filter fun x => P (R n x)
  let Z := fiber P j n y
  have inA (x : ℕ) : x ∈ A ↔ x ∈ fiber (fun _ => True) i n (R n x) ∧ R n x ∈ Z := by
    have hd := block n n x
    rw [← two_mul] at hd
    unfold A row Z
    rw [mem_filter,mem_filter,hf,mem,mem,mem,hd.1,hd.2]
    constructor
    · rintro ⟨⟨⟨hx,_,hk,hy⟩,hi⟩,hp⟩
      exact ⟨⟨hx,trivial,hi,rfl⟩,pos hx,hp,by omega,hy⟩
    · rintro ⟨⟨hx,_,hi,_⟩,_,hp,hj,hy⟩
      exact ⟨⟨⟨hx,trivial,by omega,hy⟩,hi⟩,hp⟩
  have maps (x : ℕ) (hx : x ∈ A) : R n x ∈ Z := ((inA x).mp hx).2
  have atZ (z : ℕ) (hz : z ∈ Z) :
      A.filter (fun x => R n x = z) = fiber (fun _ => True) i n z := by
    ext x
    rw [mem_filter, inA]
    constructor
    · rintro ⟨⟨hx,_⟩,rfl⟩
      exact hx
    · intro hx
      have e := (mem.mp hx).2.2.2
      rw [e]
      exact ⟨⟨hx,hz⟩,rfl⟩
  have eq : (∑ z ∈ Z, (A.filter (fun x => R n x = z)).card) = A.card := by
    simpa using sum_fiberwise_of_maps_to (g := R n) maps (fun _ => (1:ℕ))
  exact eq.symm.trans (sum_congr rfl fun z hz => congrArg card (atZ z hz))

private theorem wtSplit {i : ℕ} (hi : 0 < i) (j : ℕ) :
    wt (i+j) = wt i * 3^j := by
  rw [wt,wt,ite_eq_right (by omega : i+j ≠ 0),ite_eq_right hi.ne',q,q,
    show i+j-1 = i-1+j by omega,pow_add, mul_assoc]

theorem rows (n i j y : ℕ) (hy : y % 3 ≠ 0)
    (hf : subjects n y = fiber (fun _ => True) (i+j) (2*n) y) :
    low n i * low n j ≤ wt (i+j) * (row n y i).card ∧
      wt (i+j) * (row n y i).card ≤ top n i * top n j := by
  by_cases hi : i = 0
  · subst i
    have e : (row n y 0).card = size (fun _ => True) j n y := by
      have h := byMiddle hf (fun _ => True)
      rw [filter_true] at h
      rw [h]
      calc
        _ = ∑ _z ∈ fiber (fun _ => True) j n y, (1:ℕ) :=
          sum_congr rfl fun z hz => LocalBoxes.allEven _ n z (mem.mp hz).1 trivial
        _ = _ := by simp [size]
    rw [e, zero_add]
    simpa [low,top] using ordinary n j y hy
  have hip := Nat.pos_of_ne_zero hi
  let Z := fiber (fun z => z % 3 ≠ 0) j n y
  have eq : (row n y i).card = ∑ z ∈ Z, size (fun _ => True) i n z := by
    have e := byMiddle hf (fun z => z % 3 ≠ 0)
    have all : (row n y i).filter (fun x => R n x % 3 ≠ 0) = row n y i := by
      refine filter_true_of_mem fun x hx => indiv n x ?_
      rw [(mem_filter.mp hx).2]
      exact hip
    rw [all] at e
    exact e
  have lo : low n i * Z.card ≤ wt i * (row n y i).card := by
    rw [eq,mul_sum]
    have c : low n i * Z.card = ∑ _z ∈ Z, low n i := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    rw [c]
    exact sum_le_sum fun z hz => (ordinary n i z (mem.mp hz).2.1).1
  have up : wt i * (row n y i).card ≤ top n i * Z.card := by
    rw [eq,mul_sum]
    have c : top n i * Z.card = ∑ _z ∈ Z, top n i := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    rw [c]
    exact sum_le_sum fun z hz => (ordinary n i z (mem.mp hz).2.1).2
  obtain ⟨hlo,hup⟩ := restricted n j y hy
  rw [wtSplit hip j]
  constructor
  · calc
      _ ≤ low n i * (3^j * Z.card) := Nat.mul_le_mul_left _ hlo
      _ = 3^j * (low n i * Z.card) := by ring
      _ ≤ 3^j * (wt i * (row n y i).card) := Nat.mul_le_mul_left _ lo
      _ = _ := by ring
  · calc
      _ = 3^j * (wt i * (row n y i).card) := by ring
      _ ≤ 3^j * (top n i * Z.card) := Nat.mul_le_mul_left _ up
      _ = top n i * (3^j * Z.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hup

theorem lift (n i j y u : ℕ) (hi : 0 < i) (hj : 0 < j)
    (hf : subjects n y = fiber (fun _ => True) (i+j) (2*n) y) :
    wt (i+j) * wt i * entries n y i u ≤ top n i *
      (top n j + q (i+1) * (n + 3*j).choose (j-1)) := by
  let Z := fiber (S i u) j n y
  have eq : entries n y i u = ∑ z ∈ Z, size (fun _ => True) i n z := by
    have e : (row n y i).filter (fun x => R n (x % 2^n) = u) =
        (row n y i).filter (fun x => S i u (R n x)) := by
      ext x
      rw [mem_filter,mem_filter]
      refine and_congr_right fun hx => ?_
      rw [label,(mem_filter.mp hx).2]
      rfl
    rw [entries,e]
    exact byMiddle hf (S i u)
  have ub (z : ℕ) : wt i * size (fun _ => True) i n z ≤ top n i := by
    by_cases hz : z % 3 ≠ 0
    · exact (ordinary n i z hz).2
    have em : fiber (fun _ => True) i n z = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨_,_,he,hz'⟩ := mem.mp hx
      exact hz (hz' ▸ indiv n x (he.symm ▸ hi))
    simp [size,em]
  have up : wt i * entries n y i u ≤ top n i * Z.card := by
    rw [eq, mul_sum]
    have c : top n i * Z.card = ∑ _z ∈ Z, top n i := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    rw [c]
    exact sum_le_sum fun z _ => ub z
  have price : wt (i+j) = 3^(j-1) * q (i+1) := by
    rw [wt,ite_eq_right (by omega : i+j ≠ 0),q,q,
      show i+j-1 = i+(j-1) by omega,Nat.add_sub_cancel,pow_add]
    ring
  have hs := suffix_bound i u n j y hj (fun a b => last_bound i u a b hi)
  calc
    _ = wt (i+j) * (wt i * entries n y i u) := mul_assoc _ _ _
    _ ≤ wt (i+j) * (top n i * Z.card) := Nat.mul_le_mul_left _ up
    _ = top n i * (3^(j-1) * q (i+1) * Z.card) := by rw [price]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

end FourthLift

namespace FourthLift
noncomputable def bin (k i : ℕ) := (k.choose i : ℝ)/2^k
noncomputable def gamma : ℝ := (2+Real.sqrt 3)/6
end FourthLift


namespace FourthLift

private theorem span (a b k : ℕ) (hb : 0 < b) (h : 2*k*b ≤ b + 2*k*a) :
    b^k ≤ 2*a^k := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h' : 2*(k:ℝ)*b ≤ b + 2*(k:ℝ)*a := by exact_mod_cast h
  have hl : (1:ℝ)/2 ≤ 1 + (k:ℝ) * ((a:ℝ)/b - 1) := by
    field_simp
    linarith only [h']
  have he : (1:ℝ)/2 ≤ ((a:ℝ)/b)^k :=
    hl.trans (one_add_mul_sub_le_pow (by
      have : 0 ≤ (a:ℝ)/b := by positivity
      linarith) k)
  rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm] at he
  exact_mod_cast he

private theorem lowBound {n i a : ℕ} (ha : a + 4*i ≤ n) :
    a^i ≤ i.factorial * low n i := by
  rw [low, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left (show a ≤ n-3*i+1-i by omega) i).trans
    (Nat.pow_sub_le_descFactorial _ _)

private theorem topBound {n i b : ℕ} (hb : n + 3*i ≤ b) :
    i.factorial * top n i ≤ b^i := by
  rw [top, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hb _)

private theorem compareNat {n k i j : ℕ} (hij : i+j = k) (hkn : 4*k ≤ n)
    (hspan : (n+3*k)^k ≤ 2*(n-4*k)^k) :
    k.choose i * top (2*n) k ≤ 2^k*2*(low n i * low n j) ∧
    top n i * top n j * 2^k ≤ 2*k.choose i*low (2*n) k := by
  let a := n-4*k
  let b := n+3*k
  have fac : k.choose i * i.factorial * j.factorial = k.factorial := by
    have he := Nat.choose_mul_factorial_mul_factorial (show i ≤ k by omega)
    rwa [show k-i = j by omega] at he
  have hi : a^i ≤ i.factorial * low n i := lowBound (by unfold a; omega)
  have hj : a^j ≤ j.factorial * low n j := lowBound (by unfold a; omega)
  have hk : (2*a)^k ≤ k.factorial * low (2*n) k := lowBound (by unfold a; omega)
  have ui : i.factorial * top n i ≤ b^i := topBound (by unfold b; omega)
  have uj : j.factorial * top n j ≤ b^j := topBound (by unfold b; omega)
  have uk : k.factorial * top (2*n) k ≤ (2*b)^k := topBound (by unfold b; omega)
  have pos := Nat.mul_pos i.factorial_pos j.factorial_pos
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = k.factorial * top (2*n) k := by rw [← fac]; ring
      _ ≤ (2*b)^k := uk
      _ ≤ 2^k*(2*a^k) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hspan
      _ = 2^k*2*(a^i*a^j) := by rw [← pow_add, hij]; ring
      _ ≤ 2^k*2*((i.factorial*low n i)*(j.factorial*low n j)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hj)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 2^k*((i.factorial*top n i)*(j.factorial*top n j)) := by ring
      _ ≤ 2^k*(b^i*b^j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ui uj)
      _ = 2^k*b^k := by rw [← pow_add,hij]
      _ ≤ 2^k*(2*a^k) := Nat.mul_le_mul_left _ hspan
      _ = 2*(2*a)^k := by rw [mul_pow]; ring
      _ ≤ 2*(k.factorial*low (2*n) k) := Nat.mul_le_mul_left _ hk
      _ = _ := by rw [← fac]; ring

theorem compareBin {n k : ℕ} (hk : 0 < k) (hn : 100*k^2 ≤ n) :
    0 < low (2*n) k ∧ ∀ i j : ℕ, i+j = k →
    (bin k i / 2 * top (2*n) k ≤ (low n i:ℝ) * low n j) ∧
    ((top n i:ℝ) * top n j ≤ 2 * bin k i * low (2*n) k) := by
  have hkn : 4*k ≤ n := by nlinarith only [hk,hn]
  have hs : (n+3*k)^k ≤ 2*(n-4*k)^k := by
    apply span _ _ _ (by positivity)
    have he : n-4*k+4*k = n := Nat.sub_add_cancel hkn
    nlinarith only [hn, congrArg (k * ·) he, Nat.zero_le k]
  refine ⟨Nat.choose_pos (by omega : k ≤ 2*n-3*k),?_⟩
  intro i j hij
  obtain ⟨h1,h2⟩ := compareNat hij hkn hs
  constructor
  · rw [bin, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ ((2:ℝ)^k*2)]
    exact_mod_cast h1
  · rw [bin, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast h2

theorem smaller {n k j : ℕ} (_hk : 0 < k) (_hn : 100*k^2 ≤ n) (hj : 0 < j) (hle : j ≤ k) :
    ((n+3*j).choose (j-1):ℝ) * n ≤ (top n j:ℝ) * k := by
  have he := Nat.choose_succ_right_eq (n+3*j) (j-1)
  rw [Nat.sub_add_cancel hj] at he
  have h : (n+3*j).choose (j-1)*n ≤ top n j * k := calc
    _ ≤ (n+3*j).choose (j-1)*(n+3*j-(j-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = top n j*j := he.symm
    _ ≤ _ := Nat.mul_le_mul_left _ hle
  exact_mod_cast h

end FourthLift


namespace FourthLift
open Finset

private theorem binEval (k : ℕ) (t : ℝ) :
    (∑ i ∈ range (k+1), bin k i * t^i) = ((t+1)/2)^k := by
  rw [div_pow, add_pow, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow, bin]
  ring

theorem collisionEstimate (n k : ℕ) (hk : 0 < k) (c : ℕ → ℝ)
    (hc : ∀ i ≤ k, (bin k i / 2)^2 / 3^i ≤ c i ∧
      c i ≤ (bin k i)^2 * (6/(3:ℝ)^i + 12 * ((k:ℝ)/n)) +
        (if i = k then 4*(bin k k)^2 else 0)) :
    gamma^k / (4*((k:ℝ)+1)) ≤ ∑ i ∈ range (k+1), c i ∧
    (∑ i ∈ range (k+1), c i) ≤ 32*(gamma^k + (k:ℝ)/n) := by
  let t := Real.sqrt 3 / 3
  let w := fun i => bin k i * t^i
  have ht : t^2 = 1/3 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hw (i : ℕ) : (w i)^2 = (bin k i)^2 / 3^i := by
    unfold w
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, ht, div_pow, one_pow, mul_one_div]
  have hg : (∑ i ∈ range (k+1), w i)^2 = gamma^k := by
    unfold w
    rw [binEval, ← pow_mul, mul_comm k 2, pow_mul]
    have e : ((t+1)/2)^2 = gamma := by
      unfold gamma t
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rw [e]
  constructor
  · have hsum : (∑ i ∈ range (k+1), (w i)^2) ≤ 4 * ∑ i ∈ range (k+1), c i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [hw]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (hc i (Nat.le_of_lt_succ (mem_range.mp hi))).1 (by norm_num : (0:ℝ) ≤ 4))
      exact le_of_eq (by ring)
    have hcs := sum_mul_sq_le_sq_mul_sq (range (k+1)) w (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, hg] at hcs
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 4*((k:ℝ)+1))).mpr
    exact hcs.trans ((mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring))
  · have hup : (∑ i ∈ range (k+1), (w i)^2) ≤ gamma^k := by
      rw [← hg]
      apply sum_sq_le_sq_sum_of_nonneg
      intro i _
      unfold w bin t
      positivity
    have hlast : (bin k k)^2 ≤ gamma^k := by
      have hzero := single_le_sum (s := range (k+1)) (f := fun i => (w i)^2)
        (fun _ _ => sq_nonneg _) (show 0 ∈ range (k+1) by simp)
      simpa [w, bin] using hzero.trans hup
    have hb : (∑ i ∈ range (k+1), (bin k i)^2) ≤ 1 := by
      have e : (∑ i ∈ range (k+1), bin k i) = 1 := by
        simpa using binEval k 1
      have H := sum_sq_le_sq_sum_of_nonneg (s := range (k+1)) (f := bin k)
        (fun i _ => by unfold bin; positivity)
      rwa [e, one_pow] at H
    have hn : 0 ≤ (k:ℝ)/n := div_nonneg (Nat.cast_le.mpr hk.le) (Nat.cast_nonneg n)
    calc
      _ ≤ ∑ i ∈ range (k+1), (6*(w i)^2 + 12*((k:ℝ)/n)*(bin k i)^2 +
            (if i = k then 4*(bin k k)^2 else 0)) := by
        refine sum_le_sum fun i hi => ?_
        apply (hc i (Nat.le_of_lt_succ (mem_range.mp hi))).2.trans_eq
        rw [hw]
        ring
      _ = 6*(∑ i ∈ range (k+1), (w i)^2) +
          12*((k:ℝ)/n)*(∑ i ∈ range (k+1), (bin k i)^2) + 4*(bin k k)^2 := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
        simp
      _ ≤ _ := by
        linarith only [hup, hlast, sq_nonneg (bin k k), hn, mul_le_mul_of_nonneg_left hb hn]

end FourthLift


namespace FourthLift

theorem maxEntry {n k : ℕ} (hk : 0 < k) (hn : 100*k^2 ≤ n)
    (i j : ℕ) (hij : i+j=k) (hi : 0 < i) (hj : 0 < j) (e s : ℕ)
    (hs : low (2*n) k ≤ wt k * s)
    (he : wt k * wt i * e ≤ top n i * (top n j + q (i+1) * (n + 3*j).choose (j-1))) :
    (e:ℝ) ≤ bin k i * (s:ℝ) * (3/(3:ℝ)^i + 6*((k:ℝ)/n)) := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have hb : 0 ≤ bin k i := by unfold bin; positivity
  have hw (b : ℕ) (h : 0 < b) : (0:ℝ) < wt b := by
    rw [wt, ite_eq_right h.ne', q]
    positivity
  have hwq : (wt i:ℝ)*3 = 2*(3:ℝ)^i := by
    rw [wt, ite_eq_right hi.ne', q]
    push_cast
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hi]
  have hq : (q (i+1):ℝ) = 2*(3:ℝ)^i := by simp [q]
  have ratio : (wt i:ℝ) * (3/(3:ℝ)^i + 6*((k:ℝ)/n)) =
      2*(1 + (q (i+1):ℝ)*((k:ℝ)/n)) := by
    have ht : (wt i:ℝ) * (3/(3:ℝ)^i) = 2 := by
      rw [← mul_div_assoc, hwq, mul_div_cancel_right₀ _ (by positivity)]
    rw [mul_add, ht, hq, ← hwq]
    ring
  have sm : ((n+3*j).choose (j-1):ℝ) ≤ (top n j:ℝ) * ((k:ℝ)/n) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    exact smaller hk hn hj (by omega)
  have bound : (top n i:ℝ) * top n j ≤ 2 * bin k i * ((wt k:ℝ) * s) :=
    ((compareBin hk hn).2 i j hij).2.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos (hw k hk) (hw i hi))
  calc
    _ ≤ (top n i:ℝ) * ((top n j:ℝ) + (q (i+1):ℝ) * ((n+3*j).choose (j-1):ℝ)) := by
      exact_mod_cast he
    _ ≤ (top n i:ℝ) * ((top n j:ℝ) + (q (i+1):ℝ)*((top n j:ℝ)*((k:ℝ)/n))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α := ℝ) (q (i+1)))]
    _ = (top n i:ℝ) * top n j * (1 + (q (i+1):ℝ)*((k:ℝ)/n)) := by ring
    _ ≤ 2 * bin k i * ((wt k:ℝ) * s) * (1 + (q (i+1):ℝ)*((k:ℝ)/n)) :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = bin k i * (s:ℝ) * wt k * ((wt i:ℝ) * (3/(3:ℝ)^i + 6*((k:ℝ)/n))) := by
      rw [ratio]
      ring
    _ = _ := by ring

end FourthLift


namespace FourthLift
open Finset

noncomputable def energy (n y i : ℕ) : ℝ :=
  ∑ u ∈ range (3^i), (entries n y i u:ℝ)^2

private theorem labelRange (n y i : ℕ) :
    ∀ x ∈ row n y i, R n (x % 2^n) ∈ range (3^i) := by
  intro x hx
  rw [mem_range, label, (mem_filter.mp hx).2]
  exact Nat.mod_lt _ (by positivity)

theorem rowSq (n y i : ℕ) :
    ((row n y i).card:ℝ)^2 / 3^i ≤ energy n y i ∧
    ∀ M : ℝ, (∀ u, (entries n y i u:ℝ) ≤ M) → energy n y i ≤ (row n y i).card * M := by
  have L : (∑ u ∈ range (3^i), (entries n y i u:ℝ)) = (row n y i).card := by
    simpa [entries] using (sum_fiberwise_of_maps_to (g := fun x => R n (x % 2^n))
      (labelRange n y i) (fun _ => (1:ℝ)))
  unfold energy
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < (3:ℝ)^i)).mpr
    have H := sum_mul_sq_le_sq_mul_sq (range (3^i)) (fun u => (entries n y i u:ℝ))
      (fun _ => 1)
    simpa only [mul_one, one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, L] using H
  · intro M hM
    rw [← L, sum_mul]
    refine sum_le_sum fun u _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hM u) (Nat.cast_nonneg _)

theorem splitEnergy (n k y : ℕ) (hk : ∀ x ∈ subjects n y, K (2*n) x = k) :
    ((((subjects n y) ×ˢ (subjects n y)).filter (fun w => tag n w.1 = tag n w.2)).card : ℝ) =
      ∑ i ∈ range (k+1), energy n y i := by
  have H : ∀ x ∈ subjects n y, K n x ∈ range (k+1) := by
    intro x hx
    rw [mem_range, ← hk x hx, two_mul, (block n n x).2]
    omega
  rw [natCast_card_filter, sum_product, ← sum_fiberwise_of_maps_to (g := K n) H]
  refine sum_congr rfl fun i _ => ?_
  rw [← row, ← sum_fiberwise_of_maps_to (g := fun x => R n (x % 2^n)) (labelRange n y i), energy]
  refine sum_congr rfl fun u _ => ?_
  rw [pow_two, entries, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hxu⟩ := mem_filter.mp hx
  have hxi := (mem_filter.mp hx).2
  rw [sum_boole]
  congr 2
  ext z
  simp only [row, mem_filter, tag, Prod.mk.injEq, hxi, hxu]
  exact ⟨fun h => ⟨⟨h.1,h.2.1.symm⟩,h.2.2.symm⟩, fun h => ⟨h.1.1,h.1.2.symm,h.2.symm⟩⟩

end FourthLift


namespace FourthLift
open Finset

private theorem divOne {x d : ℕ} (hd : 0 < d) :
    x/d = 1 ↔ d ≤ x ∧ x < 2*d := by
  constructor
  · intro e
    exact ⟨by simpa using (Nat.le_div_iff_mul_le hd).mp (by omega : 1 ≤ x/d),
      (Nat.div_lt_iff_lt_mul hd).mp (by omega : x/d < 2)⟩
  · rintro ⟨h1,h2⟩
    have h : 1 ≤ x/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using h1)
    have h' := (Nat.div_lt_iff_lt_mul hd).mpr h2
    omega

theorem bandEq (n k y : ℕ) (hl : 3^k < y) (hu : y < 2*3^k) :
    subjects n y = fiber (fun _ => True) k (2*n) y := by
  ext x
  rw [subjects,mem_filter,I,mem_Ico,mem,pow_succ',← divOne (by positivity),
    ← quotient]
  constructor
  · rintro ⟨he,hx⟩
    have xp : 0 < x := lt_of_lt_of_le (by positivity : 0 < 2^(2*n))
      ((divOne (by positivity : 0 < 2^(2*n))).mp (by rw [← quotient]; exact he)).1
    rw [hx] at he
    obtain ⟨l,u⟩ := (divOne (by positivity)).mp he
    refine ⟨xp,trivial,?_,hx⟩
    rcases lt_trichotomy (K (2*n) x) k with h|h|h
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt h)
      rw [pow_succ] at hh
      omega
    · exact h
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt h)
      rw [pow_succ] at hh
      omega
  · rintro ⟨_,_,e,h⟩
    rw [h,e]
    exact ⟨(divOne (by positivity)).mpr ⟨hl.le,hu⟩,rfl⟩

theorem fractions {n k : ℕ} (hk : 0 < k) (hn : 100*k^2 ≤ n)
    (i j : ℕ) (hij : i+j=k) (s r : ℕ)
    (hs : low (2*n) k ≤ wt k * s ∧ wt k * s ≤ top (2*n) k)
    (hr : low n i * low n j ≤ wt k * r ∧ wt k * r ≤ top n i * top n j) :
    bin k i / 2 * s ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2*bin k i * s := by
  obtain ⟨a,b⟩ := (compareBin hk hn).2 i j hij
  have h1 : (low (2*n) k:ℝ) ≤ wt k * (s:ℝ) := by exact_mod_cast hs.1
  have h2 : (wt k:ℝ)*s ≤ top (2*n) k := by exact_mod_cast hs.2
  have h3 : (low n i:ℝ) * low n j ≤ wt k * (r:ℝ) := by exact_mod_cast hr.1
  have h4 : (wt k:ℝ)*r ≤ (top n i:ℝ) * top n j := by exact_mod_cast hr.2
  have h0 : 0 ≤ bin k i := by unfold bin; positivity
  have hpos : (0:ℝ) < wt k := by rw [wt,ite_eq_right hk.ne',q]; positivity
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (a.trans h3)
  · apply le_of_mul_le_mul_left _ hpos
    rw [mul_left_comm (wt k:ℝ) (2*bin k i)]
    exact h4.trans (b.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))

end FourthLift

namespace FourthLift
open Finset

theorem normRow {n k y i : ℕ} (hi : i ≤ k)
    (s : ℝ) (hs : 0 < s)
    (h1 : bin k i / 2 * s ≤ ((row n y i).card:ℝ))
    (h2 : ((row n y i).card:ℝ) ≤ 2*bin k i * s)
    (h3 : 0 < i → i < k → ∀ u, (entries n y i u:ℝ) ≤
        bin k i * s * (3/(3:ℝ)^i + 6*((k:ℝ)/n))) :
    (bin k i/2)^2/3^i ≤ energy n y i/s^2 ∧
    energy n y i/s^2 ≤ (bin k i)^2 * (6/(3:ℝ)^i + 12 * ((k:ℝ)/n)) +
      (if i=k then 4*(bin k k)^2 else 0) := by
  have hb : 0 ≤ bin k i := by unfold bin; positivity
  obtain ⟨hlo,hup⟩ := rowSq n y i
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ hlo
    rw [div_mul_eq_mul_div,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
  have simple (u : ℕ) : (entries n y i u:ℝ) ≤ (row n y i).card := by
    exact_mod_cast (card_filter_le (row n y i) (fun x => R n (x % 2^n) = u))
  have sq : energy n y i/s^2 ≤ 4*(bin k i)^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine (hup _ simple).trans ?_
    rw [← sq]
    exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by ring_nf; exact le_rfl)
  by_cases he : i = k
  · rw [ite_eq_left he]
    subst i
    exact sq.trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right he, add_zero]
  by_cases iz : i = 0
  · refine sq.trans ?_
    rw [iz,pow_zero,div_one]
    have hk0 : 0 ≤ (k:ℝ)/n := by positivity
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hup _ (h3 (by omega) (by omega))).trans ?_
  refine (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤
    bin k i * s * (3/(3:ℝ)^i + 6*((k:ℝ)/n)))).trans (le_of_eq ?_)
  ring

end FourthLift

open FourthLift Finset
end

-- FourthShortFibre
section
namespace FourthLift.Short
open Finset

private def phi9 : ℕ → ℕ
  | 1 => 1
  | 4 => 2
  | 5 => 2
  | 7 => 3
  | 8 => 1
  | _ => 0

def pot (z : ℕ) := phi9 (z % 9)

private def pair9 : ℕ → ℕ × ℕ
  | 1 => (2,4)
  | 2 => (1,3)
  | 4 => (2,6)
  | 5 => (3,5)
  | 7 => (4,6)
  | 8 => (1,5)
  | _ => (1,2)

def gap (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 6*(j/2) + if j % 2 = 0 then (pair9 (z % 9)).1 else (pair9 (z % 9)).2

noncomputable def err (z j : ℕ) : ℝ :=
  (gap z j : ℝ) + pot (D z (gap z j)) - pot z + 1 - 3*j

private theorem data9 : ∀ r : Fin 9, phi9 r ≤ 3 ∧ 0 < (pair9 r).1 ∧
    (pair9 r).1 < (pair9 r).2 ∧ (pair9 r).2 ≤ 6 := by decide

theorem pot_le (z : ℕ) : pot z ≤ 3 :=
  (data9 ⟨z % 9, Nat.mod_lt _ (by decide)⟩).1

private theorem classify : ∀ r : Fin 9, r.val % 3 ≠ 0 → ∀ d : Fin 6,
    (ok 1 r.val (d.val+1) ↔ d.val+1 = (pair9 r).1 ∨ d.val+1 = (pair9 r).2) := by
  decide

private theorem listed {z b : ℕ} (hz : z % 3 ≠ 0) (hb : 0 < b) :
    ok 1 z b ↔ (b-1) % 6+1 = (pair9 (z % 9)).1 ∨ (b-1) % 6+1 = (pair9 (z % 9)).2 := by
  let d := (b-1) % 6
  have hd : d < 6 := Nat.mod_lt _ (by decide)
  have h : Nat.ModEq 9 (2^6) 1 := by decide
  have e : b = d+1+6*((b-1)/6) := by unfold d; omega
  have g : Nat.ModEq 9 (2^b*z) (2^(d+1)*(z % 9)) := by
    refine Nat.ModEq.mul ?_ (Nat.mod_mod _ _).symm
    have hh := (h.pow ((b-1)/6)).mul_left (2^(d+1))
    rw [one_pow,mul_one,← pow_mul,← pow_add,← e] at hh
    exact hh
  have c := classify ⟨z % 9,Nat.mod_lt _ (by decide)⟩
    (show (z % 9) % 3 ≠ 0 by omega) ⟨d,hd⟩
  refine Iff.trans ?_ c
  change ok 1 z b ↔ ok 1 (z % 9) (d+1)
  have a : 2^b*z % 3 = 2^(d+1)*(z % 9) % 3 := g.of_dvd (by decide : 3 ∣ 9)
  have t : 2^b*z % 9 = 2^(d+1)*(z % 9) % 9 := g
  rw [ok,ok,a,t]
  simp [hb]

theorem law {z : ℕ} (hz : z % 3 ≠ 0) :
    StrictMono (gap z) ∧ ∀ j : ℕ, 0 < j → ok 1 z (gap z j) ∧ D z (gap z j) % 3 ≠ 0 := by
  have h : 0 < (pair9 (z % 9)).1 ∧ (pair9 (z % 9)).1 < (pair9 (z % 9)).2 ∧
      (pair9 (z % 9)).2 ≤ 6 := (data9 ⟨z % 9,Nat.mod_lt _ (by decide)⟩).2
  have hm : StrictMono (gap z) := by
    apply strictMono_nat_of_lt_succ
    intro j
    cases j with
    | zero => simp [gap,h.1]
    | succ j => rw [gap,gap]; split_ifs <;> omega
  refine ⟨hm,fun j hj => ?_⟩
  have a : ok 1 z (gap z j) := by
    rw [listed hz (show 0 < gap z j from hm hj)]
    cases j with
    | zero => omega
    | succ j => rw [gap]; split <;> omega
  refine ⟨a,?_⟩
  have e := a.2.1
  have t := a.2.2.resolve_left (by decide)
  unfold D
  omega

theorem exhaust {z b : ℕ} (hz : z % 3 ≠ 0) (hb : ok 1 z b) :
    ∃ j : ℕ, 0 < j ∧ gap z j = b := by
  have hp := hb.1
  rcases (listed hz hp).mp hb with h|h
  · refine ⟨2*((b-1)/6)+1,by omega,?_⟩
    rw [gap,ite_eq_left (by omega)]
    omega
  · refine ⟨2*((b-1)/6)+1+1,by omega,?_⟩
    rw [gap,ite_eq_right (by omega)]
    omega

private def cost (z j : ℕ) : ℤ :=
  (gap z j : ℤ) + pot (D z (gap z j)) - pot z + 1 - 3*j

private def acc (z : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => acc z j + cost z (j+1)

private theorem data27 : ∀ z : Fin 27, z.val % 3 ≠ 0 → ∀ j : Fin 6,
    (-2 ≤ cost z (j.val+1) ∧ cost z (j.val+1) ≤ 2) ∧
    (-2 ≤ acc z j ∧ acc z j ≤ 2) ∧
    acc z ((j.val+1) % 6) = acc z j + cost z (j.val+1) := by
  decide +kernel

private theorem costReduce {z : ℕ} (hz : z % 3 ≠ 0) (j : ℕ) :
    cost z (j+1) = cost (z % 27) (j % 6+1) := by
  have hz9 : z % 27 % 9 = z % 9 := Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)
  let a := gap (z % 27) (j % 6+1)
  have eg : gap z (j+1) = a + 18*(j/6) := by
    unfold a
    rw [gap,gap,hz9, show j % 6 % 2 = j % 2 by omega]
    omega
  have h : Nat.ModEq 27 (2^18) 1 := by decide
  have em : Nat.ModEq 27 (2^(gap z (j+1))*z) (2^a*(z % 27)) := by
    refine Nat.ModEq.mul ?_ (Nat.mod_mod _ _).symm
    have hh := (h.pow (j/6)).mul_left (2^a)
    rw [one_pow,mul_one,← pow_mul,← pow_add,← eg] at hh
    exact hh
  have ep : pot (D z (gap z (j+1))) = pot (D (z % 27) a) := by
    have e : 2^(gap z (j+1))*z % 27 = 2^a*(z % 27) % 27 := em
    have hp : 0 < z := by omega
    have hq : 0 < z % 27 := by omega
    have hp1 : 0 < 2^(gap z (j+1))*z := by positivity
    have hp2 : 0 < 2^a*(z % 27) := by positivity
    unfold pot D
    exact congrArg phi9 (by omega)
  have eq : pot (z % 27) = pot z := by rw [pot,pot,hz9]
  unfold cost
  rw [ep,eq,eg]
  change (↑(a + 18*(j/6)) : ℤ) + ↑(pot (D (z % 27) a)) - ↑(pot z) + 1 - 3*↑(j+1) =
    ↑a + ↑(pot (D (z % 27) a)) - ↑(pot z) + 1 - 3*↑(j % 6+1)
  omega

private theorem errReduce {z : ℕ} (hz : z % 3 ≠ 0) (j : ℕ) :
    err z (j+1) = (cost (z % 27) (j % 6+1) : ℝ) := by
  rw [← costReduce hz, err, cost]
  push_cast
  rfl

private theorem boundsAt {z : ℕ} (hz : z % 3 ≠ 0) (j : ℕ) :
    (-2 ≤ cost (z % 27) (j % 6+1) ∧ cost (z % 27) (j % 6+1) ≤ 2) ∧
    (-2 ≤ acc (z % 27) (j % 6) ∧ acc (z % 27) (j % 6) ≤ 2) ∧
    acc (z % 27) ((j+1) % 6) = acc (z % 27) (j % 6) + cost (z % 27) (j % 6+1) := by
  rw [show (j+1) % 6 = (j % 6+1) % 6 by omega]
  exact data27 ⟨z % 27,Nat.mod_lt _ (by decide)⟩
    (show (z % 27) % 3 ≠ 0 by omega) ⟨j % 6,Nat.mod_lt _ (by decide)⟩

theorem small_err {z j : ℕ} (hz : z % 3 ≠ 0) (hj : 0 < j) : |err z j| ≤ 2 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [errReduce hz,abs_le]
    exact_mod_cast (boundsAt hz j).1

private theorem partialSum {z : ℕ} (hz : z % 3 ≠ 0) (N : ℕ) :
    (∑ j ∈ Icc 1 N, err z j) = (acc (z % 27) (N % 6) : ℝ) := by
  induction N with
  | zero => simp [acc]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, errReduce hz, (boundsAt hz N).2.2, Int.cast_add]

theorem cum_err {z : ℕ} (hz : z % 3 ≠ 0) (N : ℕ) :
    |∑ j ∈ Icc 1 N, err z j| ≤ 2 := by
  rw [partialSum hz,abs_le]
  exact_mod_cast (boundsAt hz N).2.1

end FourthLift.Short


namespace FourthLift.Short
open Finset

theorem rotate (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Icc 1 n, f i) = (∑ i ∈ range n, f (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), sum_range_succ, ih]

theorem abel (e f : ℕ → ℝ) (he : ∀ m, (∑ i ∈ range m, e i) ≤ 2)
    (hf : ∀ i, 0 ≤ f i) (hd : Antitone f) (n : ℕ) :
    (∑ i ∈ range n, e i * f i) ≤ 2*f 0 := by
  suffices h : (∑ i ∈ range n, e i * f i) ≤ 2*f 0 + ((∑ i ∈ range n, e i)-2)*f n by
    exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (he n)) (hf n)))
  induction n with
  | zero => simp
  | succ n ih =>
    have hz := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he (n+1)))
      (sub_nonneg.mpr (hd (Nat.le_succ n)))
    rw [sum_range_succ] at hz
    rw [sum_range_succ,sum_range_succ]
    linarith

end FourthLift.Short


namespace FourthLift.Short
open Finset
noncomputable section

private def count (H k : ℕ) : ℝ := H.choose k
private def edge (H k : ℕ) : ℝ := count H k - count (H-1) k

private theorem edge_pos (H k : ℕ) : 0 ≤ edge H k := by
  unfold edge count
  exact sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_choose k (Nat.sub_le H 1))

private theorem edge_step (H k : ℕ) : edge (H+1) (k+1) = count H k := by
  simp [edge,count,Nat.choose_succ_succ]

private theorem mirror (F : ℕ → ℝ) (H : ℕ) :
    (∑ j ∈ Icc 1 H, F (H-j)) = ∑ r ∈ range H, F r := by
  rw [rotate, ← sum_range_reflect F H]
  apply sum_congr rfl
  intro i _
  rw [Nat.sub_sub, add_comm i 1]

private theorem count_sum (H k : ℕ) :
    (∑ j ∈ Icc 1 H, count (H-j) k) = count H (k+1) := by
  rw [mirror (fun r => count r k)]
  induction H with
  | zero => simp [count]
  | succ H ih =>
    rw [sum_range_succ, ih]
    simp [count,Nat.choose_succ_succ,add_comm]

private theorem edge_sum (H k : ℕ) :
    (∑ j ∈ Icc 1 H, edge (H-j) k) ≤ edge H (k+1) := by
  rw [mirror (fun r => edge r k)]
  induction H with
  | zero => simp [edge]
  | succ H ih =>
    rw [sum_range_succ,edge_step]
    apply (add_le_add_left ih _).trans
    cases H with
    | zero => simp [edge,count]
    | succ H => rw [edge_step]; unfold edge; simp

private theorem penalty (H k : ℕ) :
    H * edge H k = (k:ℝ) * count H k := by
  cases H with
  | zero => cases k <;> simp [count]
  | succ H =>
    cases k with
    | zero => simp [edge,count]
    | succ k =>
      rw [edge_step]
      unfold count
      have he := Nat.choose_mul (n:=H+1) (k:=k+1) (s:=1) (by omega)
      simp at he
      rw [mul_comm _ ((Nat.choose (H+1) (k+1)):ℝ)]
      exact_mod_cast he.symm

private theorem errCount {z : ℕ} (hz : z % 3 ≠ 0) (H k : ℕ) :
    (∑ j ∈ Icc 1 H, err z j * count (H-j) k) ≤ 2*edge H (k+1) := by
  cases H with
  | zero => simp [edge]
  | succ H =>
    rw [edge_step,rotate]
    refine abel (fun i => err z (i+1)) (fun i => count (H+1-(i+1)) k)
      (fun m => ?_) (fun i => by unfold count; positivity) ?_ _
    · rw [← rotate (err z)]
      exact (abs_le.mp (cum_err hz m)).2
    · intro i j hij
      dsimp [count]
      exact_mod_cast Nat.choose_le_choose k (show H+1-(j+1) ≤ H+1-(i+1) by omega)

private def rawSize (k n z : ℕ) : ℝ := size (fun _ => True) k n z

private def slack (k n H z : ℕ) : ℝ := (n:ℝ) + k - 3*H - pot z
private def val (s : ℝ) (H k : ℕ) : ℝ := s * count H k - 2*k*edge H k

private theorem val_sum {z : ℕ} (hz : z % 3 ≠ 0) (s : ℝ) (H k : ℕ) :
    val s H (k+1) ≤ ∑ j ∈ Icc 1 H, val (s-err z j) (H-j) k := by
  unfold val
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, count_sum]
  push_cast
  linarith only [errCount hz H k, mul_le_mul_of_nonneg_left (edge_sum H k) (by positivity : (0:ℝ) ≤ 2*k)]

private theorem exactSlack {k n H z j : ℕ} (hj : j ≤ H) (hg : gap z j ≤ n) :
    slack (k+1) n H z - err z j = slack k (n-gap z j) (H-j) (D z (gap z j)) := by
  unfold slack err
  rw [Nat.cast_sub hg,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one]
  ring

private theorem emptySlack {k n H z j : ℕ} (hj : j ≤ H) (hg : n < gap z j) :
    val (slack (k+1) n H z - err z j) (H-j) k ≤ 0 := by
  apply sub_nonpos.mpr
  apply le_trans _ (mul_nonneg (by positivity) (edge_pos (H-j) k))
  by_cases h : H-j < k
  · simp [count,Nat.choose_eq_zero_of_lt h]
  apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold count; positivity)
  have hnj : (n:ℝ)+1 ≤ gap z j := by exact_mod_cast hg
  have hjk : (k:ℝ)+j ≤ H := by exact_mod_cast (show k+j ≤ H by omega)
  unfold slack err
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (D z (gap z j)),
    Nat.cast_nonneg (α:=ℝ) (pot (D z (gap z j)))]

private theorem less (k n H z : ℕ) (hz : z % 3 ≠ 0) :
    (∑ j ∈ Icc 1 H, if gap z j ≤ n then rawSize k (n-gap z j) (D z (gap z j)) else 0)
      ≤ rawSize (k+1) n z := by
  let F (b : ℕ) : ℝ := if ok k z b then rawSize k (n-b) (D z b) else 0
  have hf : rawSize (k+1) n z = ∑ b ∈ Icc 1 n, F b := by
    unfold F rawSize
    rw [tails]
    push_cast
    apply sum_congr rfl
    intro b _
    split <;> simp
  rw [hf, ← sum_filter]
  let A := (Icc 1 H).filter fun j => gap z j ≤ n
  have sub : A.image (gap z) ⊆ Icc 1 n := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨((law hz).2 j (mem_Icc.mp hj).1).1.1,h⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F) sub (by
    intro b _ _
    unfold F rawSize
    split <;> positivity))
  rw [sum_image (law hz).1.injective.injOn]
  apply sum_le_sum
  intro j hj
  have h := ((law hz).2 j (mem_Icc.mp (mem_filter.mp hj).1).1).1
  have a : ok k z (gap z j) := ⟨h.1,h.2.1,Or.inr (h.2.2.resolve_left (by decide))⟩
  exact le_of_eq (ite_eq_left a).symm

private theorem subSolution (U : ℝ) (hu : 0 ≤ U) (k n H z : ℕ) (hz : z % 3 ≠ 0)
    (h : slack k n H z + 2*k ≤ U) :
    val (slack k n H z) H k ≤ U * rawSize k n z := by
  induction k generalizing n H z with
  | zero =>
    have he : (1:ℝ) ≤ rawSize 0 n z := by
      unfold rawSize size
      have he := (ordinary n 0 z hz).1
      simp [low,wt,size] at he
      exact_mod_cast (card_pos.mpr he)
    have hl := mul_le_mul_of_nonneg_left he hu
    simp [val,count] at h ⊢
    linarith
  | succ k ih =>
    apply (val_sum hz _ _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (less k n H z hz) hu)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨hj,hjH⟩ := mem_Icc.mp hj
    split
    next hg =>
      rw [exactSlack hjH hg]
      apply ih _ _ _ ((law hz).2 j hj).2
      rw [← exactSlack hjH hg]
      push_cast at h
      linarith only [h,(abs_le.mp (small_err hz hj)).1]
    next hg =>
      rw [mul_zero]
      exact emptySlack hjH (lt_of_not_ge hg)

theorem sharp_lower {k n z : ℕ} (hk : 100 ≤ k) (hn : 20*k ≤ n) (hz : z % 3 ≠ 0) :
    (((n + k/2)/3).choose k:ℝ) ≤ 100 * size (fun _ => True) k n z := by
  let H := (n+k/2)/3
  have hm : 6*(k:ℝ) ≤ H := by exact_mod_cast (show 6*k ≤ H by unfold H; omega)
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkc : 100 ≤ (k:ℝ) := by exact_mod_cast hk
  have h1 : 2*(n:ℝ)+k ≤ 6*H+5 := by
    exact_mod_cast (show 2*n+k ≤ 6*H+5 by unfold H; omega)
  have h2 : 6*(H:ℝ) ≤ 2*n+k := by
    exact_mod_cast (show 6*H ≤ 2*n+k by unfold H; omega)
  have h3 : (pot z:ℝ) ≤ 3 := by exact_mod_cast pot_le z
  have hS : slack k n H z + 2*k ≤ 3*k := by
    unfold slack
    linarith [Nat.cast_nonneg (α:=ℝ) (pot z)]
  have hsl : (k:ℝ)/2 - 3 ≤ slack k n H z := by unfold slack; linarith
  have hb := subSolution _ (by positivity) _ _ _ _ hz hS
  have he := mul_le_mul_of_nonneg_right hm (edge_pos H k)
  rw [penalty] at he
  have hc : 0 ≤ count H k := by unfold count; positivity
  have hf : (k:ℝ)/10 * count H k ≤ 3*k * rawSize k n z := by
    apply le_trans _ hb
    unfold val
    linarith only [he,hc,mul_le_mul_of_nonneg_right hsl hc,mul_le_mul_of_nonneg_right hkc hc]
  change count H k ≤ 100 * rawSize k n z
  apply le_of_mul_le_mul_left _ hkp
  linarith only [hf,mul_nonneg hkp.le (show 0 ≤ rawSize k n z by unfold rawSize; positivity)]

end
end FourthLift.Short


namespace FourthLift.Short
open Finset

private noncomputable def stepCost (t : ℝ) := t * (1-(1-t)/4) * (1/(1-t^3))

private theorem shortGeom {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (n : ℕ) :
    (∑ i ∈ range n, x^i) ≤ 1/(1-x) := by
  have e : (∑ i ∈ range n, x^i)*(1-x) = 1-x^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (by linarith : 0 < 1-x), e]
  exact sub_le_self _ (pow_nonneg hx _)

private theorem powError {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    {a b : ℕ} (he : |(a:ℝ)-b| ≤ 2) :
    t^a ≤ t^b * (1-((a:ℝ)-b)*(1-t)+4*(1-t)^2) := by
  have hp : 0 < t := by linarith
  have ha : a ≤ b+2 := by
    exact_mod_cast (show (a:ℝ) ≤ b+2 by linarith only [(abs_le.mp he).2])
  have hb : b ≤ a+2 := by
    exact_mod_cast (show (b:ℝ) ≤ a+2 by linarith only [(abs_le.mp he).1])
  rcases (show a+2=b ∨ a+1=b ∨ a=b ∨ a=b+1 ∨ a=b+2 by omega) with e|e|e|e|e
  · subst b
    rw [pow_add, mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    push_cast
    have hq : 0 ≤ 4*t^2+2*(1-t)-3 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg (1-t)) hq]
  · subst b
    rw [pow_succ, mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    push_cast
    nlinarith only [mul_nonneg (sq_nonneg (1-t)) (by linarith : 0 ≤ 4*t-1)]
  · subst a
    apply le_mul_of_one_le_right (by positivity)
    linarith [sq_nonneg (1-t)]
  · subst a
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    nlinarith [sq_nonneg (1-t)]
  · subst a
    rw [pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    nlinarith [sq_nonneg (1-t)]

private theorem costFacts {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1) :
    0 < stepCost t ∧ 4/(1-t) ≤ 100*stepCost t*t^3 ∧
    t^2*((1+4*(1-t)^2)*(1/(1-t^3))+(1-t)*2) ≤ stepCost t := by
  have hp : 0 < t := by linarith
  have hu : 0 < 1-t := by linarith
  have hp3 : 0 < 1-t^3 := sub_pos.mpr (pow_lt_one₀ hp.le htu (by decide))
  have hfac : 0 < 1-(1-t)/4 := by linarith
  have h3 : 1-t^3 ≤ 3*(1-t) := by
    nlinarith only [mul_nonneg (sq_nonneg (1-t)) (by linarith : 0 ≤ t+2)]
  unfold stepCost
  refine ⟨by positivity,?_,?_⟩
  · have hnum : 12 ≤ 100*t*(1-(1-t)/4)*t^3 := by
      have low := mul_le_mul (show (9:ℝ)/10 ≤ t by linarith)
        (show (9:ℝ)/10 ≤ 1-(1-t)/4 by linarith) (by norm_num) hp.le
      have high := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10)
        (show (9:ℝ)/10 ≤ t by linarith) 3
      nlinarith only [mul_le_mul low high (by norm_num) (by positivity)]
    field_simp
    nlinarith only [h3,mul_le_mul_of_nonneg_right hnum hu.le]
  · have hnum : t*(1+10*(1-t)^2) ≤ 1-(1-t)/4 := by
      have hsmall : 10*t*(1-t) ≤ 3/4 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hu.le]
    have he : (1+4*(1-t)^2)*(1/(1-t^3))+(1-t)*2 ≤
        (1+10*(1-t)^2)*(1/(1-t^3)) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h3 hu.le]
    apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg t))
    calc
      _ = t*(t*(1+10*(1-t)^2))*(1/(1-t^3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hp.le) (by positivity)

private theorem upperBase {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1) (n z : ℕ)
    (hz : z % 3 ≠ 0) : (size (fun _ => True) 1 n z:ℝ)*t^n ≤
      100*stepCost t*t^(pot z) := by
  have hp : 0 < t := by linarith
  have upper : size (fun _ => True) 1 n z ≤ n+3 := by
    have h := (ordinary n 1 z hz).2
    simp only [wt, q, top, ite_false, Nat.choose_one_right, mul_one,
      Nat.sub_self, pow_zero, Nat.reduceEqDiff] at h
    omega
  have he : (n:ℝ)*t^n ≤ 1/(1-t) := by
    apply le_trans _ (shortGeom hp.le htu n)
    calc
      _ = ∑ _ ∈ range n,t^n := by simp
      _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_of_le_one hp.le htu.le (mem_range.mp hi).le
  have ht1 : t^n ≤ 1/(1-t) := by
    refine (pow_le_one₀ hp.le htu.le).trans ?_
    rw [le_div_iff₀ (by linarith : 0 < 1-t)]
    linarith
  have hf := costFacts ht htu
  calc
    _ ≤ ((n:ℝ)+3)*t^n := mul_le_mul_of_nonneg_right (by exact_mod_cast upper) (by positivity)
    _ ≤ 4/(1-t) := by rw [show (4:ℝ)/(1-t)=4*(1/(1-t)) by ring]; nlinarith only [he,ht1]
    _ ≤ _ := hf.2.1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le htu.le (pot_le z)) (mul_nonneg (by norm_num) hf.1.le))

private theorem sumShort {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    {z : ℕ} (hz : z % 3 ≠ 0) (n : ℕ) :
    (∑ j ∈ Icc 1 n, t^(gap z j + pot (D z (gap z j)))) ≤
      t^(pot z)*stepCost t := by
  let f := fun i : ℕ => (t^3)^i
  let e := fun i : ℕ => -err z (i+1)
  have hp : 0 < t := by linarith
  have ht3 : t^3 < 1 := pow_lt_one₀ hp.le htu (by decide)
  have sumE (m : ℕ) : (∑ i ∈ range m,e i) ≤ 2 := by
    unfold e
    rw [sum_neg_distrib, ← rotate (err z) m]
    linarith only [(abs_le.mp (cum_err hz m)).1]
  have wE : (∑ i ∈ range n,e i * f i) ≤ 2 := by
    have hdec : Antitone f := fun _ _ hij => pow_le_pow_of_le_one
      (by positivity : 0 ≤ t^3) ht3.le hij
    simpa only [f, pow_zero, mul_one] using
      abel e f sumE (fun i => by unfold f; positivity) hdec n
  have wF : (∑ i ∈ range n,f i) ≤ 1/(1-t^3) := shortGeom (by positivity) ht3 n
  rw [rotate]
  calc
    _ ≤ ∑ i ∈ range n, t^(pot z) * (t^2*((1+4*(1-t)^2)*f i + (1-t)*(e i*f i))) := by
      refine sum_le_sum fun i _ => ?_
      have he : ((gap z (i+1)+pot (D z (gap z (i+1))) : ℕ):ℝ) -
          ((pot z + (2 + 3*i):ℕ):ℝ) = err z (i+1) := by
        unfold err
        push_cast
        ring
      have l := powError ht htu (he.symm ▸ small_err hz (Nat.succ_pos i) :
        |((gap z (i+1)+pot (D z (gap z (i+1))) : ℕ):ℝ) - ((pot z+(2+3*i):ℕ):ℝ)| ≤ 2)
      rw [he,pow_add t (pot z),pow_add t 2,pow_mul t 3] at l
      refine l.trans_eq ?_
      unfold e f
      ring
    _ = t^(pot z) * (t^2*((1+4*(1-t)^2)*(∑ i ∈ range n,f i) +
        (1-t)*(∑ i ∈ range n,e i*f i))) := by
      rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum,mul_sum]
    _ ≤ t^(pot z) * (t^2*((1+4*(1-t)^2)*(1/(1-t^3))+(1-t)*2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left wF (by positivity : 0 ≤ 1+4*(1-t)^2),
        mul_le_mul_of_nonneg_left wE (by linarith : 0 ≤ 1-t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (costFacts ht htu).2.2 (by positivity)

private theorem sumLegal {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    {z k : ℕ} (hz : z % 3 ≠ 0) (hk : 0 < k) (n : ℕ) :
    (∑ b ∈ (Icc 1 n).filter (ok k z), t^(b + pot (D z b))) ≤
      t^(pot z)*stepCost t := by
  have hp : 0 < t := by linarith
  have hm := (law hz).1
  have sub : (Icc 1 n).filter (ok k z) ⊆ (Icc 1 n).image (gap z) := by
    intro b hb
    obtain ⟨hbn,ho⟩ := mem_filter.mp hb
    have h1 : ok 1 z b := ⟨ho.1,ho.2.1,Or.inr (ho.2.2.resolve_left hk.ne')⟩
    obtain ⟨j,hj,he⟩ := exhaust hz h1
    have hjn : j ≤ n := (hm.id_le j).trans (he.le.trans (mem_Icc.mp hbn).2)
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,hjn⟩,he⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  rw [sum_image hm.injective.injOn]
  exact sumShort ht htu hz n

private theorem upperPot {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    (n k z : ℕ) (hk : 0 < k) (hz : z % 3 ≠ 0) :
    (size (fun _ => True) k n z:ℝ)*t^n ≤ 100*(stepCost t)^k*t^(pot z) := by
  have hp : 0 < t := by linarith
  have hs := (costFacts ht htu).1
  induction k, hk using Nat.le_induction generalizing n z with
  | base => rw [pow_one]; exact upperBase ht htu n z hz
  | succ k hk ih =>
    change 0 < k at hk
    rw [tails, ← sum_filter, Nat.cast_sum, sum_mul]
    calc
      _ ≤ ∑ b ∈ (Icc 1 n).filter (ok k z), 100*(stepCost t)^k*t^(b+pot (D z b)) := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨hbn,ho⟩ := mem_filter.mp hb
        have hle := (mem_Icc.mp hbn).2
        have h1 : ok 1 z b := ⟨ho.1,ho.2.1,Or.inr (ho.2.2.resolve_left hk.ne')⟩
        obtain ⟨j,hj,he⟩ := exhaust hz h1
        have hnz := ((law hz).2 j hj).2
        rw [he] at hnz
        have hstep := mul_le_mul_of_nonneg_right (ih (n-b) (D z b) hnz)
          (by positivity : 0 ≤ t^b)
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at hstep
        refine hstep.trans_eq ?_
        rw [pow_add]
        ring
      _ ≤ 100*(stepCost t)^k * (t^(pot z)*stepCost t) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sumLegal ht htu hz hk n) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem sharp_upper {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    (n k z : ℕ) (hk : 0 < k) (hz : z % 3 ≠ 0) :
    (size (fun _ => True) k n z:ℝ)*t^n ≤ 100*(t*(1-(1-t)/4)*(1/(1-t^3)))^k := by
  have hp : 0 < t := by linarith
  have hs := (costFacts ht htu).1
  exact (upperPot ht htu n k z hk hz).trans
    (mul_le_of_le_one_right (by positivity : 0 ≤ 100*(stepCost t)^k)
      (pow_le_one₀ hp.le htu.le))

end FourthLift.Short


namespace FourthLift.Short
open Finset

private theorem binPeak {H i : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p+q = 1) (he : (H:ℝ)*p = i) (hi : i ≤ H) :
    1 ≤ ((H:ℝ)+1) * (p^i * q^(H-i) * H.choose i) := by
  let F : ℕ → ℝ := fun j => p^j * q^(H-j) * H.choose j
  have h0 (j : ℕ) : 0 ≤ F j := by unfold F; positivity
  have step (j : ℕ) (hj : j < H) :
      F (j+1) * (((j:ℝ)+1)*q) = F j * (((H:ℝ)-j)*p) := by
    have h : (H.choose (j+1):ℝ) * ((j:ℝ)+1) = (H.choose j:ℝ) * ((H:ℝ)-j) := by
      rw [← Nat.cast_sub hj.le]
      exact_mod_cast Nat.choose_succ_right_eq H j
    unfold F
    rw [pow_succ p j, show H-j = H-(j+1)+1 by omega, pow_succ q]
    calc
      _ = p^j * p * (q^(H-(j+1)) * q) * ((H.choose (j+1):ℝ) * ((j:ℝ)+1)) := by ring
      _ = _ := by rw [h]; ring
  have diff (j : ℕ) :
      ((H:ℝ)-j)*p - ((j:ℝ)+1)*q = (i:ℝ)-j-q := by
    linarith only [he, congrArg ((j:ℝ) * ·) hpq]
  have inc (j : ℕ) (hj : j < i) : F j ≤ F (j+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*q by positivity)
    rw [step j (by omega)]
    apply mul_le_mul_of_nonneg_left _ (h0 j)
    have hj' : (j:ℝ)+1 ≤ i := by exact_mod_cast hj
    linarith only [diff j,hj',hpq,hp]
  have dec (j : ℕ) (hj : i ≤ j) (hlt : j < H) : F (j+1) ≤ F j := by
    apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*q by positivity)
    rw [step j hlt]
    apply mul_le_mul_of_nonneg_left _ (h0 j)
    have hj' : (i:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [diff j,hj',hq]
  have hmax (j : ℕ) (hj : j ≤ H) : F j ≤ F i := by
    rcases le_total j i with h|h
    · clear hj
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih => exact (inc j hj).trans ih
    · induction j,h using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj' ih => exact (dec j hj' (by omega)).trans (ih (by omega))
  calc
    (1:ℝ) = (p+q)^H := by rw [hpq, one_pow]
    _ = ∑ j ∈ range (H+1), F j := add_pow p q H
    _ ≤ ∑ _ ∈ range (H+1), F i := sum_le_sum fun j hj => hmax j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]

theorem mode {H i : ℕ} (hi : 0 < i) (hl : i < H) {t : ℝ} (ht : 0 < t)
    (he : t^3 = 1-(i:ℝ)/H) :
    (1/(1-t^3))^i ≤ ((H:ℝ)+1) * H.choose i * (t^3)^(H-i) := by
  have hH := hi.trans hl
  have hp : 0 < 1-t^3 := by rw [he, sub_sub_cancel]; positivity
  have hs : (H:ℝ)*(1-t^3) = i := by
    rw [he, sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
  have h := binPeak hp (show 0 < t^3 by positivity) (by ring) hs hl.le
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem chooseMono {n i j : ℕ} (hk : 20*j ≤ n) (hij : i ≤ j) :
    ((n + i/2)/3).choose i ≤ ((n + j/2)/3).choose j := by
  apply (Nat.choose_le_choose i (show (n+i/2)/3 ≤ (n+j/2)/3 by omega)).trans
  induction hij using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k h ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih

end FourthLift.Short
end

end FourthUniformInternal
