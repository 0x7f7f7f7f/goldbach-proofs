import Mathlib
import Conjectures.Erdos.P1020.Compute

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Checker.Digits
section
open Finset
namespace Checker
def num (w : ℕ) (u : ℕ → ℕ) (N : ℕ) : ℕ := ∑ n ∈ range N, u n * 2 ^ (w * n)
def numZ (w : ℕ) (c : ℕ → ℤ) (N : ℕ) : ℤ := ∑ n ∈ range N, c n * 2 ^ (w * n)
theorem modEq_sum {m : ℤ} {N : ℕ} {a b : ℕ → ℤ} (h : ∀ n, a n ≡ b n [ZMOD m]) :
    ∑ n ∈ range N, a n ≡ ∑ n ∈ range N, b n [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun n _ => (h n).dvd
section
variable {w N : ℕ} {u v : ℕ → ℕ}
theorem num_succ : num w u (N + 1) = 2 ^ (w * N) * u N + num w u N := by
  simp [num, sum_range_succ]; ring
theorem num_lt (hu : ∀ n, u n < 2 ^ w) : num w u N < 2 ^ (w * N) := by
  induction N with
  | zero => simp [num]
  | succ N ih =>
    rw [num_succ, Nat.mul_succ, pow_add]
    have := hu N
    calc _ < 2 ^ (w * N) * u N + 2 ^ (w * N) := by omega
      _ = 2 ^ (w * N) * (u N + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
theorem testBit_num (hu : ∀ n, u n < 2 ^ w) (n : ℕ) {r : ℕ} (hr : r < w) :
    (num w u N).testBit (w * n + r) = (decide (n < N) && (u n).testBit r) := by
  induction N with
  | zero => simp [num]
  | succ N ih =>
    rw [num_succ, Nat.testBit_two_pow_mul_add _ (num_lt hu)]
    split_ifs with h
    · rw [ih]
      have : n < N + 1 ↔ n < N := by
        constructor
        · intro _
          by_contra hn
          have := Nat.mul_le_mul_left w (Nat.le_of_not_lt hn)
          omega
        · omega
      simp [this]
    · rcases lt_trichotomy n N with hn | rfl | hn
      · exfalso
        have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hn)
        rw [Nat.mul_succ] at this
        omega
      · simp
      · have h₁ := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hn)
        rw [Nat.mul_succ] at h₁
        have h₂ : ¬ n < N + 1 := by omega
        simp only [h₂, decide_false, Bool.false_and]
        exact Nat.testBit_lt_two_pow ((hu N).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem eq_of_bits (hw : 0 < w) {a b : ℕ}
    (h : ∀ n r, r < w → a.testBit (w * n + r) = b.testBit (w * n + r)) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have := h (i / w) (i % w) (Nat.mod_lt _ hw)
  rwa [Nat.div_add_mod] at this
theorem shift_land_num (hw : 0 < w) (hu : ∀ n, u n < 2 ^ w) {s : ℕ} (hv : ∀ n, v n < 2 ^ (w - s)) :
    num w u N >>> s &&& num w v N = num w (fun n => u n >>> s &&& v n) N := by
  have hv' : ∀ n, v n < 2 ^ w := fun n =>
    (hv n).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  refine eq_of_bits hw fun n r hr => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_num hv' _ hr,
    testBit_num (fun n => Nat.lt_of_le_of_lt Nat.and_le_right (hv' n)) _ hr, Nat.testBit_and,
    Nat.testBit_shiftRight]
  by_cases h : s + r < w
  · rw [show s + (w * n + r) = w * n + (s + r) by ring, testBit_num hu _ h]
    cases decide (n < N) <;> simp
  · have : (v n).testBit r = false :=
      Nat.testBit_lt_two_pow ((hv n).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this]
theorem land_num (hw : 0 < w) (hu : ∀ n, u n < 2 ^ w) (hv : ∀ n, v n < 2 ^ w) :
    num w u N &&& num w v N = num w (fun n => u n &&& v n) N := by
  simpa using shift_land_num (s := 0) hw hu (by simpa using hv)
theorem shiftRight_num (hu : ∀ n, u n < 2 ^ w) (k : ℕ) :
    num w u (k + N) >>> (w * k) = num w (fun n => u (k + n)) N := by
  rw [Nat.shiftRight_eq_div_pow, num, sum_range_add]
  have h : ∑ n ∈ range N, u (k + n) * 2 ^ (w * (k + n)) =
      2 ^ (w * k) * num w (fun n => u (k + n)) N := by
    rw [num, mul_sum]
    exact sum_congr rfl fun n _ => by rw [mul_add, pow_add]; ring
  rw [h, Nat.add_mul_div_left _ _ (by positivity)]
  have : (∑ n ∈ range k, u n * 2 ^ (w * n)) / 2 ^ (w * k) = 0 := Nat.div_eq_of_lt (num_lt hu)
  omega
theorem num_mul (k : ℕ) : num w u N * k = num w (fun n => u n * k) N := by
  simp only [num, sum_mul]; exact sum_congr rfl fun n _ => by ring
theorem num_mono {M : ℕ} (h : N ≤ M) (hu : ∀ n, N ≤ n → u n = 0) : num w u M = num w u N := by
  refine (sum_subset (range_mono h) fun n _ hn => ?_).symm
  rw [hu n (by simpa using hn), zero_mul]
theorem num_modEq : (num w u N : ℤ) ≡ ∑ n ∈ range N, (u n : ℤ) [ZMOD 2 ^ w - 1] := by
  rw [num]
  push_cast
  refine modEq_sum fun n => ?_
  have h : (2 : ℤ) ^ w ≡ 1 [ZMOD 2 ^ w - 1] := (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
  simpa [pow_mul] using (Int.ModEq.refl (u n : ℤ)).mul (h.pow n)
theorem numZ_modEq {c : ℕ → ℤ} : numZ w c N ≡ ∑ n ∈ range N, c n [ZMOD 2 ^ w - 1] := by
  rw [numZ]
  refine modEq_sum fun n => ?_
  have h : (2 : ℤ) ^ w ≡ 1 [ZMOD 2 ^ w - 1] := (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
  simpa [pow_mul] using (Int.ModEq.refl (c n)).mul (h.pow n)
end
theorem cast_num {w N : ℕ} {u : ℕ → ℕ} : (num w u N : ℤ) = numZ w (fun n => u n) N := by
  simp [num, numZ]
@[simp] theorem sel_true {α : Type} (x y : α) : sel true x y = x := rfl
@[simp] theorem sel_false {α : Type} (x y : α) : sel false x y = y := rfl
def sgn : Bool → ℕ → ℤ
  | true, X => -X
  | false, X => X
@[simp] theorem sgn_true (X : ℕ) : sgn true X = -X := rfl
@[simp] theorem sgn_false (X : ℕ) : sgn false X = X := rfl
theorem signed_spec {α : Type} (g h : Bool) (x y : ℕ) (k : Bool → ℕ → α) :
    ∃ g' X', sgn g' X' = sgn g x + sgn h y ∧ signed g h x y k = k g' X' := by
  have h₁ : ∀ h : Nat.ble y x = true, ((x - y : ℕ) : ℤ) = x - y := fun h =>
    Nat.cast_sub (Nat.le_of_ble_eq_true h)
  have h₂ : ∀ h : Nat.ble y x = false, ((y - x : ℕ) : ℤ) = y - x := fun h =>
    Nat.cast_sub (by
      have := (Nat.ble_eq_true_of_le (n := y) (m := x)).mt (by simp [h])
      omega)
  cases g <;> cases h
  · exact ⟨false, _, by simp, rfl⟩
  · change ∃ g' X', _ ∧ (Bool.rec (k true (y - x)) (k false (x - y)) (Nat.ble y x) : α) = _
    rcases hb : Nat.ble y x with _ | _
    · exact ⟨true, y - x, by simp only [sgn_true, sgn_false, h₂ hb]; ring, rfl⟩
    · exact ⟨false, x - y, by simp only [sgn_true, sgn_false, h₁ hb]; ring, rfl⟩
  · change ∃ g' X', _ ∧ (Bool.rec (k false (y - x)) (k true (x - y)) (Nat.ble y x) : α) = _
    rcases hb : Nat.ble y x with _ | _
    · exact ⟨false, y - x, by simp only [sgn_true, sgn_false, h₂ hb]; ring, rfl⟩
    · exact ⟨true, x - y, by simp only [sgn_true, sgn_false, h₁ hb]; ring, rfl⟩
  · exact ⟨true, x + y, by simp; ring, rfl⟩
theorem sgn_flip (g h : Bool) (x y : ℕ) : sgn (flip g h) (Nat.mul x y) = sgn g x * sgn h y := by
  cases g <;> cases h <;> simp [flip]
theorem shiftBy_spec {B : ℕ} {g : Bool} {X : ℕ} (h : 0 ≤ (B : ℤ) + sgn g X) :
    (shiftBy B g X : ℤ) = B + sgn g X := by
  cases g
  · simp [shiftBy]
  · simp only [shiftBy, sgn_true, sel_true, Nat.sub_eq] at h ⊢
    omega
structure Small (w : ℕ) (o : ℕ → ℕ) (c : ℕ → ℤ) : Prop where
  pos : 0 < w
  bit : ∀ n, o n ≤ 1
  lt : ∀ n, |c n| < 2 ^ (w - 1)
  zero : ∀ n, o n = 0 → c n = 0
namespace Small
variable {w N : ℕ} {o : ℕ → ℕ} {c : ℕ → ℤ} (H : Small w o c)
include H
theorem two : 2 ^ w = 2 * 2 ^ (w - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel H.pos]
theorem digit (n : ℕ) : (((c n + o n * 2 ^ (w - 1)).toNat : ℕ) : ℤ) = c n + o n * 2 ^ (w - 1) := by
  have h₁ := H.bit n
  have h₂ := abs_lt.1 (H.lt n)
  refine Int.toNat_of_nonneg ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h₁ with h | h
  · simp [h, H.zero n h]
  · simp only [h, Nat.cast_one, one_mul]; linarith
theorem digit_lt (n : ℕ) : (c n + o n * 2 ^ (w - 1)).toNat < 2 ^ w := by
  zify
  rw [H.digit, show (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) by exact_mod_cast H.two]
  have h₁ : (o n : ℤ) ≤ 1 := by exact_mod_cast H.bit n
  have h₂ := abs_lt.1 (H.lt n)
  nlinarith
theorem shiftBy {g : Bool} {X : ℕ} (hX : sgn g X = numZ w c N) :
    Checker.shiftBy (num w o N <<< (w - 1)) g X = num w (fun n => (c n + o n * 2 ^ (w - 1)).toNat) N := by
  have h : ((num w o N <<< (w - 1) : ℕ) : ℤ) + sgn g X =
      (num w (fun n => (c n + o n * 2 ^ (w - 1)).toNat) N : ℕ) := by
    rw [hX, cast_num, numZ, numZ, Nat.shiftLeft_eq, num]
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by
      have := H.digit n
      rw [this]; ring
  have := shiftBy_spec (B := num w o N <<< (w - 1)) (g := g) (X := X) (by rw [h]; positivity)
  rw [h] at this
  exact_mod_cast this
theorem positive : Checker.positive w (num w o N) (num w (fun n => (c n + o n * 2 ^ (w - 1)).toNat) N) =
    num w (fun n => (c n).toNat) N := by
  have hw : w - (w - 1) = 1 := by have := H.pos; omega
  have ho : ∀ n, o n < 2 ^ (w - (w - 1)) := fun n => by rw [hw]; have := H.bit n; omega
  have hp : 0 < 2 ^ (w - 1) := by positivity
  simp only [Checker.positive, Nat.land_eq, Nat.shiftRight_eq, Nat.sub_eq, Nat.pow_eq, Nat.mul_eq]
  rw [shift_land_num H.pos H.digit_lt ho, num_mul, land_num H.pos H.digit_lt]
  · refine sum_congr rfl fun n _ => ?_
    congr 1
    dsimp only
    set z := (c n + o n * 2 ^ (w - 1)).toNat with hz
    have h₀ : (z : ℤ) = _ := H.digit n
    have h₁ : z < 2 * 2 ^ (w - 1) := H.two ▸ H.digit_lt n
    have h₂ := abs_lt.1 (H.lt n)
    rw [Nat.shiftRight_eq_div_pow]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (H.bit n) with h | h
    · simp [h, H.zero n h]
    · rw [h, Nat.cast_one, one_mul] at h₀
      rcases lt_or_ge (c n) 0 with hc | hc
      · have : z / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by zify; linarith)
        rw [this, h]
        simp [Int.toNat_of_nonpos hc.le]
      · have h₃ : 2 ^ (w - 1) ≤ z := by zify; linarith
        have : z / 2 ^ (w - 1) = 1 := by
          rw [Nat.div_eq_iff hp]; constructor <;> omega
        rw [this, h, Nat.and_self, one_mul, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_sub_mod h₃, Nat.mod_eq_of_lt (by omega)]
        zify [h₃]
        rw [Int.toNat_of_nonneg hc, h₀]; ring
  · intro n
    have : (c n + o n * 2 ^ (w - 1)).toNat >>> (w - 1) &&& o n ≤ 1 :=
      Nat.and_le_right.trans (H.bit n)
    calc _ ≤ 1 * (2 ^ (w - 1) - 1) := Nat.mul_le_mul_right _ this
      _ < 2 ^ w := by rw [H.two]; omega
end Small
theorem absSum_spec {w N : ℕ} (hw : 0 < w) {c : ℕ → ℤ} {g : Bool} {X : ℕ} (hX : sgn g X = numZ w c N)
    (h : ∑ n ∈ range N, |c n| < 2 ^ w - 1) :
    (absSum w (num w (fun n => (c n).toNat) N) g X : ℤ) = ∑ n ∈ range N, |c n| := by
  have hm : ((2 ^ w - 1 : ℕ) : ℤ) = 2 ^ w - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
  have hp : 0 < 2 ^ w - 1 := by
    have := Nat.one_lt_two_pow (n := w) (by omega); omega
  have h₀ : 0 ≤ ∑ n ∈ range N, |c n| := sum_nonneg fun _ _ => abs_nonneg _
  rw [← Int.emod_eq_of_lt h₀ h]
  change (((2 * (num w (fun n => (c n).toNat) N % (2 ^ w - 1)) +
    sel g (X % (2 ^ w - 1)) (2 ^ w - 1 - X % (2 ^ w - 1))) % (2 ^ w - 1) : ℕ) : ℤ) = _
  rw [Int.natCast_emod, hm]
  change _ ≡ _ [ZMOD 2 ^ w - 1]
  have h₁ : (((num w (fun n => (c n).toNat) N % (2 ^ w - 1) : ℕ)) : ℤ) ≡
      ∑ n ∈ range N, ((c n).toNat : ℤ) [ZMOD 2 ^ w - 1] := by
    rw [Int.natCast_emod, hm]; exact (Int.mod_modEq _ _).trans num_modEq
  have h₂ : ((sel g (X % (2 ^ w - 1)) (2 ^ w - 1 - X % (2 ^ w - 1)) : ℕ) : ℤ) ≡
      - ∑ n ∈ range N, c n [ZMOD 2 ^ w - 1] := by
    refine Int.ModEq.trans ?_ (numZ_modEq (w := w)).neg
    rw [← hX]
    cases g
    · simp only [sel_false, sgn_false]
      rw [Nat.cast_sub (Nat.mod_lt _ hp).le, hm, Int.natCast_emod, hm]
      refine Int.modEq_iff_dvd.2 ⟨-1 - (X : ℤ) / (2 ^ w - 1), ?_⟩
      have := Int.mul_ediv_add_emod (X : ℤ) (2 ^ w - 1)
      linear_combination this
    · simp only [sel_true, sgn_true, neg_neg]
      rw [Int.natCast_emod, hm]; exact Int.mod_modEq _ _
  have h₃ : ∑ n ∈ range N, |c n| = 2 * ∑ n ∈ range N, ((c n).toNat : ℤ) + -∑ n ∈ range N, c n := by
    rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rcases le_total 0 (c n) with h | h
    · rw [abs_of_nonneg h, Int.toNat_of_nonneg h]; ring
    · rw [abs_of_nonpos h, Int.toNat_of_nonpos h]; simp
  rw [h₃]
  push_cast
  exact (h₁.mul_left 2).add (by exact_mod_cast h₂)
theorem size_spec {w N : ℕ} {o : ℕ → ℕ} {c : ℕ → ℤ} (H : Small w o c) {g : Bool} {X : ℕ}
    (hX : sgn g X = numZ w c N) (h : ∑ n ∈ range N, |c n| < 2 ^ w - 1) :
    (size w (num w o N) g X : ℤ) = ∑ n ∈ range N, |c n| := by
  unfold size
  rw [show Nat.shiftLeft (num w o N) (Nat.sub w 1) = num w o N <<< (w - 1) from rfl, H.shiftBy hX,
    H.positive, absSum_spec H.pos hX h]
end Checker
end

-- Checker.Packed
section
open Finset
namespace Checker
def Rep (w D : ℕ) (t₁ t₂ : ℂ) (a b : ℕ) (X : ℤ) (M : ℕ) (v : ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℤ) (i j : ι → ℕ), (∀ k, i k ≤ a ∧ j k ≤ b) ∧
    X = ∑ k, c k * 2 ^ (w * (i k + D * j k)) ∧ ∑ k, |c k| ≤ (M : ℤ) ∧
    v = ∑ k, (c k : ℂ) * (t₁ ^ i k * t₂ ^ j k)
namespace Rep
variable {w D a b a' b' M M' : ℕ} {t₁ t₂ v v' : ℂ} {X X' : ℤ}
theorem zero : Rep w D t₁ t₂ a b 0 0 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, by simp⟩
theorem single {c : ℤ} {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    Rep w D t₁ t₂ a b (c * 2 ^ (w * (i + D * j))) c.natAbs (c * (t₁ ^ i * t₂ ^ j)) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => i, fun _ => j, by simp [hi, hj]⟩
theorem mono (h : Rep w D t₁ t₂ a b X M v) (ha : a ≤ a') (hb : b ≤ b') (hM : M ≤ M') :
    Rep w D t₁ t₂ a' b' X M' v := by
  obtain ⟨ι, _, c, i, j, hd, hX, hc, hv⟩ := h
  exact ⟨ι, _, c, i, j, fun k => ⟨(hd k).1.trans ha, (hd k).2.trans hb⟩, hX,
    hc.trans (by exact_mod_cast hM), hv⟩
theorem add (h : Rep w D t₁ t₂ a b X M v) (h' : Rep w D t₁ t₂ a b X' M' v') :
    Rep w D t₁ t₂ a b (X + X') (M + M') (v + v') := by
  obtain ⟨ι, _, c, i, j, hd, hX, hc, hv⟩ := h
  obtain ⟨κ, _, c', i', j', hd', hX', hc', hv'⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim c c', Sum.elim i i', Sum.elim j j', ?_, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact hd k
    · exact hd' k
  · simp [hX, hX']
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    push_cast
    exact add_le_add hc hc'
  · simp [hv, hv']
theorem mul (h : Rep w D t₁ t₂ a b X M v) (h' : Rep w D t₁ t₂ a' b' X' M' v') :
    Rep w D t₁ t₂ (a + a') (b + b') (X * X') (M * M') (v * v') := by
  obtain ⟨ι, _, c, i, j, hd, hX, hc, hv⟩ := h
  obtain ⟨κ, _, c', i', j', hd', hX', hc', hv'⟩ := h'
  refine ⟨ι × κ, inferInstance, fun k => c k.1 * c' k.2, fun k => i k.1 + i' k.2,
    fun k => j k.1 + j' k.2, fun k => ⟨add_le_add (hd _).1 (hd' _).1, add_le_add (hd _).2 (hd' _).2⟩,
    ?_, ?_, ?_⟩
  · rw [hX, hX', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      rw [show w * (i k + i' l + D * (j k + j' l)) = w * (i k + D * j k) + w * (i' l + D * j' l) by
        ring, pow_add]
      ring
  · simp only [abs_mul, Fintype.sum_prod_type]
    rw [← sum_mul_sum]
    push_cast
    exact mul_le_mul hc hc' (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · rw [hv, hv', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by push_cast; rw [pow_add, pow_add]; ring
theorem smul (h : Rep w D t₁ t₂ a b X M v) (k : ℤ) :
    Rep w D t₁ t₂ a b (k * X) (k.natAbs * M) (k * v) := by
  simpa using (single (w := w) (D := D) (t₁ := t₁) (t₂ := t₂) (a := 0) (b := 0) (c := k)
    le_rfl le_rfl).mul h
theorem norm_le (h : Rep w D t₁ t₂ a b X M v) (h₁ : ‖t₁‖ = 1) (h₂ : ‖t₂‖ = 1) : ‖v‖ ≤ M := by
  obtain ⟨ι, _, c, i, j, -, -, hc, rfl⟩ := h
  calc _ ≤ ∑ k, ‖(c k : ℂ) * (t₁ ^ i k * t₂ ^ j k)‖ := norm_sum_le _ _
    _ = ∑ k, |(c k : ℝ)| := sum_congr rfl fun k _ => by simp [h₁, h₂]
    _ ≤ M := by exact_mod_cast hc
def term (D : ℕ) (t₁ t₂ : ℂ) (n : ℕ) : ℂ := t₁ ^ (n % D) * t₂ ^ (n / D)
theorem norm_term (h₁ : ‖t₁‖ = 1) (h₂ : ‖t₂‖ = 1) (n : ℕ) : ‖term D t₁ t₂ n‖ = 1 := by
  simp [term, h₁, h₂]
theorem digits (h : Rep w D t₁ t₂ a b X M v) (ha : a < D) {N : ℕ} (hN : D * (b + 1) ≤ N) :
    ∃ c : ℕ → ℤ, (∀ n, c n ≠ 0 → n % D ≤ a ∧ n / D ≤ b) ∧ X = numZ w c N ∧
      ∑ n ∈ range N, |c n| ≤ (M : ℤ) ∧ v = ∑ n ∈ range N, (c n : ℂ) * term D t₁ t₂ n := by
  obtain ⟨ι, _, c, i, j, hd, hX, hc, hv⟩ := h
  have hD : 0 < D := by omega
  let f := fun k => i k + D * j k
  have hmod : ∀ k, f k % D = i k := fun k => by
    simp only [f, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ((hd k).1.trans_lt ha)
  have hdiv : ∀ k, f k / D = j k := fun k => by
    simp only [f]
    rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt ((hd k).1.trans_lt ha), zero_add]
  have hf : ∀ k ∈ (univ : Finset ι), f k ∈ range N := fun k _ => by
    rw [mem_range]
    refine lt_of_lt_of_le ?_ hN
    have := Nat.mul_le_mul_left D (hd k).2
    have := (hd k).1
    simp only [f, Nat.mul_succ]; omega
  refine ⟨fun n => ∑ k with f k = n, c k, fun n hn => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk, -⟩ := exists_ne_zero_of_sum_ne_zero hn
    rw [← (mem_filter.1 hk).2, hmod, hdiv]; exact hd k
  · rw [hX, numZ, ← sum_fiberwise_of_maps_to hf]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun k hk => by rw [← (mem_filter.1 hk).2]
  · refine le_trans ?_ hc
    rw [← sum_fiberwise_of_maps_to hf]
    exact sum_le_sum fun n _ => abs_sum_le_sum_abs _ _
  · rw [hv, ← sum_fiberwise_of_maps_to hf]
    refine sum_congr rfl fun n _ => ?_
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun k hk => by rw [← (mem_filter.1 hk).2, term, hmod, hdiv]
theorem of_digits {c : ℕ → ℤ} {N : ℕ} (hc : ∀ n, c n ≠ 0 → n % D ≤ a ∧ n / D ≤ b)
    (hM : ∑ n ∈ range N, |c n| ≤ (M : ℤ)) :
    Rep w D t₁ t₂ a b (numZ w c N) M (∑ n ∈ range N, (c n : ℂ) * term D t₁ t₂ n) := by
  classical
  refine ⟨Fin N, inferInstance, fun n => c n, fun n => if c n = 0 then 0 else n % D,
    fun n => if c n = 0 then 0 else n / D, fun n => ?_, ?_, ?_, ?_⟩
  · by_cases h : c n = 0
    · simp [h]
    · simpa [h] using hc n h
  · rw [numZ, sum_range]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : c n = 0
    · simp [h]
    · simp [h, Nat.mod_add_div]
  · rwa [sum_range] at hM
  · rw [sum_range]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : c n = 0
    · simp [h]
    · simp [h, term]
end Rep
def box (D n₁ n₂ n : ℕ) : ℕ := if n % D < n₁ ∧ n / D < n₂ then 1 else 0
theorem box_le (D n₁ n₂ n : ℕ) : box D n₁ n₂ n ≤ 1 := by unfold box; split_ifs <;> simp
theorem box_eq_zero {D n₁ n₂ n : ℕ} : box D n₁ n₂ n = 0 ↔ ¬ (n % D < n₁ ∧ n / D < n₂) := by
  unfold box; split_ifs with h <;> simp [h]
theorem box_large {D n₁ n₂ n : ℕ} (h : D * n₂ ≤ n) (hD : 0 < D) : box D n₁ n₂ n = 0 :=
  box_eq_zero.2 fun h' => absurd h'.2 (not_lt.2 ((Nat.le_div_iff_mul_le hD).2 (by linarith)))
theorem sum_box {D n₁ n₂ : ℕ} (h : n₁ ≤ D) (f : ℕ → ℕ) :
    ∑ n ∈ range (D * n₂), box D n₁ n₂ n * f n = ∑ j ∈ range n₂, ∑ i ∈ range n₁, f (i + D * j) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · obtain rfl : n₁ = 0 := by omega
    simp
  suffices ∀ m ≤ n₂, ∑ n ∈ range (D * m), box D n₁ n₂ n * f n =
      ∑ j ∈ range m, ∑ i ∈ range n₁, f (i + D * j) from this n₂ le_rfl
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    rw [sum_range_succ, ← ih (by omega), Nat.mul_succ, sum_range_add]
    congr 1
    rw [← sum_subset (range_mono h)]
    · refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      have : box D n₁ n₂ (D * m + i) = 1 := by
        rw [box, ite_eq_left]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_add_div hD,
          Nat.div_eq_of_lt (by omega : i < D)]
        omega
      rw [this, one_mul, add_comm]
    · intro i hi hi'
      have hi := mem_range.1 hi
      have : box D n₁ n₂ (D * m + i) = 0 := box_eq_zero.2 fun h' => by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at h'
        exact hi' (mem_range.2 h'.1)
      rw [this, zero_mul]
theorem ones_eq {w D n₁ n₂ N : ℕ} (hw : 0 < w) (h : n₁ ≤ D) (hD : 0 < D) (hN : D * n₂ ≤ N) :
    ones w D n₁ n₂ = num w (box D n₁ n₂) N := by
  rw [num_mono hN fun n hn => box_large hn hD, num, sum_box h]
  have h₁ : ∀ {v n : ℕ}, 0 < v → (2 ^ (v * n) - 1) / (2 ^ v - 1) = ∑ i ∈ range n, 2 ^ (v * i) := by
    intro v n hv
    have := Nat.geomSum_eq (Nat.one_lt_two_pow hv.ne' : 2 ≤ 2 ^ v) n
    simp only [← pow_mul] at this
    exact this.symm
  change (2 ^ (w * n₁) - 1) / (2 ^ w - 1) * ((2 ^ (w * D * n₂) - 1) / (2 ^ (w * D) - 1)) = _
  rw [h₁ hw, h₁ (Nat.mul_pos hw hD), sum_mul_sum, sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [← pow_add]; congr 1; ring
theorem sum_box_one {D n₁ n₂ N : ℕ} (h : n₁ ≤ D) (hD : 0 < D) (hN : D * n₂ ≤ N) :
    ∑ n ∈ range N, box D n₁ n₂ n = n₁ * n₂ := by
  have h₁ : ∑ n ∈ range N, box D n₁ n₂ n = ∑ n ∈ range (D * n₂), box D n₁ n₂ n * 1 := by
    simp only [mul_one]
    refine (sum_subset (range_mono hN) fun n _ hn => box_large (by simpa using hn) hD).symm
  rw [h₁, sum_box h]
  simp [mul_comm]
theorem Rep.small {w D a b M : ℕ} {t₁ t₂ v : ℂ} {X : ℤ} (h : Rep w D t₁ t₂ a b X M v) (hw : 0 < w)
    (ha : a < D) (hM : M < 2 ^ (w - 1)) : ∃ c : ℕ → ℤ, Small w (box D (a + 1) (b + 1)) c ∧
      X = numZ w c (D * (b + 1)) ∧ ∑ n ∈ range (D * (b + 1)), |c n| ≤ (M : ℤ) ∧
      (∀ n, c n ≠ 0 → n % D ≤ a ∧ n / D ≤ b) ∧
      v = ∑ n ∈ range (D * (b + 1)), (c n : ℂ) * Rep.term D t₁ t₂ n := by
  have hD : 0 < D := by omega
  obtain ⟨c, hcd, hX, hcM, hv⟩ := h.digits ha le_rfl
  refine ⟨c, ⟨hw, box_le _ _ _, fun n => ?_, fun n h => ?_⟩, hX, hcM, hcd, hv⟩
  · have hM' : (M : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hM
    by_cases hn : n < D * (b + 1)
    · exact ((single_le_sum (f := fun n => |c n|) (fun _ _ => abs_nonneg _)
        (mem_range.2 hn)).trans hcM).trans_lt hM'
    · have : c n = 0 := by
        by_contra h
        have h₁ := (hcd n h).2
        have : b + 1 ≤ n / D := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact not_lt.1 hn)
        omega
      rw [this]; simp
  · by_contra h'
    have := hcd n h'
    exact absurd h (by simp only [box_eq_zero, not_not]; omega)
theorem Rep.size_eq {w D a b M : ℕ} {g : Bool} {X : ℕ}
    (hw : 0 < w) (ha : a < D) (hM : M < 2 ^ (w - 1)) {c : ℕ → ℤ}
    (hc : Small w (box D (a + 1) (b + 1)) c) (hX : sgn g X = numZ w c (D * (b + 1)))
    (hcM : ∑ n ∈ range (D * (b + 1)), |c n| ≤ (M : ℤ)) :
    (size w (ones w D (a + 1) (b + 1)) g X : ℤ) = ∑ n ∈ range (D * (b + 1)), |c n| := by
  have hM' : (M : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hM
  have hs : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have h1 : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
  rw [ones_eq hw ha (by omega) le_rfl]
  exact size_spec hc hX (by linarith)
theorem Rep.size {w D a b M : ℕ} {t₁ t₂ v : ℂ} {g : Bool} {X : ℕ}
    (h : Rep w D t₁ t₂ a b (sgn g X) M v) (hw : 0 < w) (ha : a < D) (hM : M < 2 ^ (w - 1)) :
    Rep w D t₁ t₂ a b (sgn g X) (Checker.size w (ones w D (a + 1) (b + 1)) g X) v := by
  obtain ⟨c, hc, hX, hcM, hcd, hv⟩ := h.small hw ha hM
  have := Rep.size_eq (b := b) hw ha hM hc hX hcM
  have h' := Rep.of_digits (w := w) (t₁ := t₁) (t₂ := t₂) hcd (N := D * (b + 1)) this.ge
  rw [← hX, ← hv] at h'
  exact h'
end Checker
end

-- Checker.Trim
section
open Finset
namespace Checker
section
variable {w N s : ℕ} {o : ℕ → ℕ} {d : ℕ → ℤ}
theorem mask_num (hw : 0 < w) {u : ℕ → ℕ} (hu : ∀ n, u n < 2 ^ w) (ho : ∀ n, o n ≤ 1) :
    num w u N &&& num w o N * (2 ^ w - 1) = num w (fun n => o n * u n) N := by
  have hp : 0 < 2 ^ w := by positivity
  rw [num_mul, land_num hw hu]
  · refine sum_congr rfl fun n _ => ?_
    dsimp only
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (ho n) with h | h
    · simp [h]
    · rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hu n)]
  · intro n
    calc _ ≤ 1 * (2 ^ w - 1) := Nat.mul_le_mul_right _ (ho n)
      _ < 2 ^ w := by omega
theorem Small.cut (H : Small w o d) (hs : s < w) :
    ((num w (fun n => (d n + o n * 2 ^ (w - 1)).toNat) N >>> s &&&
      num w o N * (2 ^ (w - s) - 1) : ℕ) : ℤ) - (num w o N <<< (w - 1 - s) : ℕ) =
      numZ w (fun n => d n / 2 ^ s) N := by
  have hp : 0 < 2 ^ (w - s) := by positivity
  have hv : ∀ n, o n * (2 ^ (w - s) - 1) < 2 ^ (w - s) := fun n => by
    calc _ ≤ 1 * (2 ^ (w - s) - 1) := Nat.mul_le_mul_right _ (H.bit n)
      _ < _ := by omega
  rw [num_mul, shift_land_num H.pos H.digit_lt hv, cast_num, Nat.shiftLeft_eq, num_mul, cast_num,
    numZ, numZ, numZ, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sub_mul]
  congr 1
  have hz := H.digit n
  have hlt := H.digit_lt n
  set z := (d n + o n * 2 ^ (w - 1)).toNat
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (H.bit n) with h | h
  · simp [h, H.zero n h]
  · have h₁ : z >>> s < 2 ^ (w - s) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rwa [Nat.sub_add_cancel hs.le]
    rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h₁,
      Nat.shiftRight_eq_div_pow]
    push_cast
    rw [hz, h, Nat.cast_one, one_mul,
      show (2 : ℤ) ^ (w - 1) = 2 ^ (w - 1 - s) * 2 ^ s by rw [← pow_add]; congr 1; omega,
      Int.add_mul_ediv_right _ _ (by positivity)]
    ring
theorem lt_shiftRight_mul (s S : ℕ) : S < (S >>> s + 1) * 2 ^ s := by
  rw [Nat.shiftRight_eq_div_pow, mul_comm]
  exact Nat.lt_mul_div_succ S (by positivity)
theorem abs_ediv_le (s : ℕ) (c : ℤ) : |c / 2 ^ s| * 2 ^ s ≤ |c| + (2 ^ s - 1) := by
  have hp : (0 : ℤ) < 2 ^ s := by positivity
  have h₁ := Int.mul_ediv_add_emod c (2 ^ s)
  have h₂ := Int.emod_nonneg c hp.ne'
  have h₃ := Int.emod_lt_of_pos c hp
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Int.ediv_nonneg h hp.le)]; nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (Int.ediv_nonpos_of_nonpos_of_neg h hp)]; nlinarith
theorem Small.sum_ediv (H : Small w o d) {S m : ℕ} (hS : ∑ n ∈ range N, |d n| = (S : ℤ))
    (hm : ∑ n ∈ range N, o n = m) :
    ∑ n ∈ range N, |d n / 2 ^ s| ≤ ((S >>> s + m : ℕ) : ℤ) := by
  have hp : (0 : ℤ) < 2 ^ s := by positivity
  have h₁ : (∑ n ∈ range N, |d n / 2 ^ s|) * 2 ^ s ≤ S + m * (2 ^ s - 1) := by
    rw [← hS, ← hm]
    push_cast
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (H.bit n) with h | h
    · simp [h, H.zero n h]
    · simpa [h] using abs_ediv_le s (d n)
  have h₂ : (S : ℤ) < (((S >>> s : ℕ) : ℤ) + 1) * 2 ^ s := by
    exact_mod_cast lt_shiftRight_mul s S
  rw [← Int.lt_add_one_iff]
  refine lt_of_mul_lt_mul_right ?_ hp.le
  rw [Nat.cast_add]
  have : (0 : ℤ) ≤ m := by positivity
  linarith [add_mul ((S >>> s : ℕ) + (m : ℤ)) 1 (2 ^ s : ℤ), add_mul ((S >>> s : ℕ) : ℤ) m (2 ^ s : ℤ), add_mul ((S >>> s : ℕ) : ℤ) 1 (2 ^ s : ℤ), mul_sub (m : ℤ) (2 ^ s) 1]
theorem Small.kept (H : Small w o d) {m : ℕ} (hm : ∑ n ∈ range N, o n = m)
    (h : ∑ n ∈ range N, |d n| < 2 ^ w - 1) :
    ((ds w (2 * ds w (num w (fun n => (d n).toNat) N) + (m * 2 ^ (w - 1) +
      (2 ^ w - 1 - ds w (num w (fun n => (d n + o n * 2 ^ (w - 1)).toNat) N)))) : ℕ) : ℤ) =
      ∑ n ∈ range N, |d n| := by
  have hw := H.pos
  have hμ : ((2 ^ w - 1 : ℕ) : ℤ) = 2 ^ w - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
  have hp : 0 < 2 ^ w - 1 := by
    have := Nat.one_lt_two_pow (n := w) (by omega); omega
  have h₀ : 0 ≤ ∑ n ∈ range N, |d n| := sum_nonneg fun _ _ => abs_nonneg _
  rw [← Int.emod_eq_of_lt h₀ h]
  have hds : ∀ x, ds w x = x % (2 ^ w - 1) := fun _ => rfl
  simp only [hds]
  rw [Int.natCast_emod, hμ]
  change _ ≡ _ [ZMOD 2 ^ w - 1]
  have h₁ : (((num w (fun n => (d n).toNat) N % (2 ^ w - 1) : ℕ)) : ℤ) ≡
      ∑ n ∈ range N, ((d n).toNat : ℤ) [ZMOD 2 ^ w - 1] := by
    rw [Int.natCast_emod, hμ]; exact (Int.mod_modEq _ _).trans num_modEq
  set K := num w (fun n => (d n + o n * 2 ^ (w - 1)).toNat) N with hK
  have h₂ : ((2 ^ w - 1 - K % (2 ^ w - 1) : ℕ) : ℤ) ≡
      -∑ n ∈ range N, (((d n + o n * 2 ^ (w - 1)).toNat : ℕ) : ℤ) [ZMOD 2 ^ w - 1] := by
    refine Int.ModEq.trans ?_ (num_modEq (w := w)).neg
    rw [← hK, Nat.cast_sub (Nat.mod_lt _ hp).le, hμ, Int.natCast_emod, hμ]
    refine Int.modEq_iff_dvd.2 ⟨-1 - (K : ℤ) / (2 ^ w - 1), ?_⟩
    have := Int.mul_ediv_add_emod (K : ℤ) (2 ^ w - 1)
    linear_combination this
  have h₃ : ∑ n ∈ range N, |d n| = 2 * ∑ n ∈ range N, ((d n).toNat : ℤ) +
      ((m : ℤ) * 2 ^ (w - 1) + -∑ n ∈ range N, (((d n + o n * 2 ^ (w - 1)).toNat : ℕ) : ℤ)) := by
    rw [← hm]
    push_cast
    rw [mul_sum, sum_mul, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [H.digit n]
    rcases le_total 0 (d n) with h | h
    · rw [abs_of_nonneg h, Int.toNat_of_nonneg h]; ring
    · rw [abs_of_nonpos h, Int.toNat_of_nonpos h]; push_cast; ring
  rw [h₃]
  push_cast
  exact (h₁.mul_left 2).add (Int.ModEq.add_left _ (by exact_mod_cast h₂))
end
end Checker
end

-- Checker.Arith
section
open Finset
namespace Checker
variable {t₁ t₂ : ℂ}
structure Torus (t₁ t₂ : ℂ) : Prop where
  fst : ‖t₁‖ = 1
  snd : ‖t₂‖ = 1
theorem Torus.norm (T : Torus t₁ t₂) (i j : ℕ) : ‖t₁ ^ i * t₂ ^ j‖ = 1 := by simp [T.fst, T.snd]
theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl
theorem TM.force_eq {α : Type} (p : TM) (f : TM → α) : p.force f = f p := by
  obtain ⟨g, X, M, e⟩ := p
  simp only [TM.force, TM.on, Checker.force_eq]
  cases g <;> rfl
namespace Par
variable {P : Par}
structure Good (P : Par) : Prop where
  s : 1 ≤ P.s
  w : P.s < P.w
  D : 4 * P.a < P.D
theorem good (h : P.ok = true) : P.Good := by
  simp only [ok, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2.1, Nat.le_of_ble_eq_true h.2.2⟩
def unit (P : Par) (t₁ t₂ : ℂ) : ℂ := 2 ^ P.s * (t₁ ^ P.a * t₂ ^ P.b)
theorem norm_unit (T : Torus t₁ t₂) : ‖P.unit t₁ t₂‖ = 2 ^ P.s := by
  rw [unit, norm_mul, T.norm]; simp
def Near (P : Par) (t₁ t₂ : ℂ) (p : TM) (f : ℂ) : Prop :=
  ∃ v, Rep P.w P.D t₁ t₂ (2 * P.a) (2 * P.b) (sgn p.g p.X) p.M v ∧ ‖f * P.unit t₁ t₂ - v‖ ≤ p.e
def Holds (P : Par) (t₁ t₂ : ℂ) (p : TM) (f : ℂ) : Prop :=
  P.half ≤ p.M ∨ P.Near t₁ t₂ p f
theorem trim_spec (H : P.Good) (T : Torus t₁ t₂) {g : Bool} {Z e M : ℕ} {v : ℂ} {f : ℂ}
    (hv : Rep P.w P.D t₁ t₂ (4 * P.a) (4 * P.b) (sgn g Z) M v) (hM : M < 2 ^ (P.w - 1))
    (he : ‖f * (P.unit t₁ t₂ * P.unit t₁ t₂) - v‖ ≤ e) : P.Near t₁ t₂ (P.trim g Z e) f := by
  obtain ⟨w, s, a, b, D⟩ := P
  obtain ⟨hs, hsw, hD⟩ := H
  dsimp only at hs hsw hD hv hM
  have hw : 0 < w := by omega
  have hD0 : 0 < D := by omega
  set k := a + D * b with hk
  set N₁ := D * (4 * b + 1) with hN₁
  obtain ⟨c, hcd, hX, hcM, rfl⟩ := hv.digits hD (N := k + N₁) (by omega)
  have hsmall : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have hMZ : (M : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hM
  have hc0 : ∀ n, N₁ ≤ n → c n = 0 := fun n hn => by
    by_contra h
    have := (hcd n h).2
    have h₂ : 4 * b + 1 ≤ n / D := (Nat.le_div_iff_mul_le hD0).2 (by rw [mul_comm]; exact hn)
    omega
  have hclt : ∀ n, |c n| < 2 ^ (w - 1) := fun n => by
    by_cases hn : n < k + N₁
    · exact ((single_le_sum (f := fun n => |c n|) (fun _ _ => abs_nonneg _)
        (mem_range.2 hn)).trans hcM).trans_lt hMZ
    · rw [hc0 n (by omega)]; simp
  obtain ⟨o₁, eo₁⟩ : ∃ o, o = box 1 1 N₁ := ⟨_, rfl⟩
  obtain ⟨o₂, eo₂⟩ : ∃ o, o = box D (2 * a + 1) (2 * b + 1) := ⟨_, rfl⟩
  have hb₁ : ∀ n, o₁ n ≤ 1 := by rw [eo₁]; exact box_le _ _ _
  have hb₂ : ∀ n, o₂ n ≤ 1 := by rw [eo₂]; exact box_le _ _ _
  have hb : ∀ n, o₂ n = 0 ∨ o₂ n = 1 := fun n => Nat.le_one_iff_eq_zero_or_eq_one.1 (hb₂ n)
  let d := fun n => if o₂ n = 1 then c (k + n) else 0
  have H₁ : Small w o₁ c := ⟨hw, hb₁, hclt, fun n h => hc0 n (by
    simpa [eo₁, box_eq_zero, Nat.mod_one] using h)⟩
  have H₂ : Small w o₂ d := ⟨hw, hb₂, fun n => by
    by_cases h : o₂ n = 1
    · simpa only [d, h, ite_true] using hclt _
    · simp [d, h], fun n h => by simp [d, h]⟩
  have hbox : ∀ n, o₂ n = 1 → n % D ≤ 2 * a ∧ n / D ≤ 2 * b := fun n h => by
    by_contra h'
    have : o₂ n = 0 := by rw [eo₂]; exact box_eq_zero.2 fun h'' => h' ⟨by omega, by omega⟩
    omega
  have hshift : ∀ n, o₂ n = 1 → (k + n) % D = a + n % D ∧ (k + n) / D = b + n / D := fun n h => by
    have h₁ := hbox n h
    have h₂ := Nat.mod_add_div n D
    have h₃ : k + n = (a + n % D) + D * (b + n / D) := by rw [hk, mul_add]; omega
    rw [h₃, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hD0, Nat.mod_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega)]
    omega
  have ho₁ : ∀ n, o₂ n = 1 → o₁ (k + n) = 1 := fun n h => by
    have h₁ := hbox n h
    have h₂ := hshift n h
    have : (k + n) / D < 4 * b + 1 := by omega
    have : k + n < N₁ := by rw [hN₁, mul_comm]; exact (Nat.div_lt_iff_lt_mul hD0).1 this
    simp only [eo₁, box, Nat.mod_one, Nat.div_one]
    simp [this]
  have hle : D * (2 * b + 1) ≤ N₁ := Nat.mul_le_mul_left D (by omega)
  have hkeep : Par.keep ⟨w, s, a, b, D⟩ = num w o₂ N₁ := by
    rw [eo₂]; exact ones_eq hw (show 2 * a + 1 ≤ D by omega) hD0 hle
  have hfull : Par.full ⟨w, s, a, b, D⟩ = num w o₁ (k + N₁) := by
    rw [eo₁]; exact ones_eq (n₂ := D * (4 * b + 1)) hw le_rfl one_pos (by omega)
  have hcount : ∑ n ∈ range N₁, o₂ n = (2 * a + 1) * (2 * b + 1) := by
    rw [eo₂]; exact sum_box_one (by omega) hD0 hle
  have hU : shiftBy (Par.bias ⟨w, s, a, b, D⟩) g Z =
      num w (fun n => (c n + o₁ n * 2 ^ (w - 1)).toNat) (k + N₁) := by
    rw [← H₁.shiftBy hX, ← hfull]; rfl
  have hHp : positive w (Par.full ⟨w, s, a, b, D⟩)
      (num w (fun n => (c n + o₁ n * 2 ^ (w - 1)).toNat) (k + N₁)) =
      num w (fun n => (c n).toNat) (k + N₁) := by rw [hfull, H₁.positive]
  have hS : ∑ n ∈ range (k + N₁), |c n| < 2 ^ w - 1 := by
    have : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hSd : ∑ n ∈ range N₁, |d n| ≤ ∑ n ∈ range (k + N₁), |c n| := by
    rw [sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => abs_nonneg _) (sum_le_sum fun n _ => ?_)
    by_cases h : o₂ n = 1 <;> simp [d, h]
  have hK : num w (fun n => (c n + o₁ n * 2 ^ (w - 1)).toNat) (k + N₁) >>> (w * k) &&&
      Par.keepAll ⟨w, s, a, b, D⟩ = num w (fun n => (d n + o₂ n * 2 ^ (w - 1)).toNat) N₁ := by
    rw [shiftRight_num H₁.digit_lt, show Par.keepAll ⟨w, s, a, b, D⟩ = num w o₂ N₁ * (2 ^ w - 1) by
      rw [← hkeep]; rfl, mask_num hw (fun n => H₁.digit_lt _) hb₂]
    refine sum_congr rfl fun n _ => ?_
    rcases hb n with h | h
    · simp [d, h]
    · simp [d, h, ho₁ n h]
  have hHK : num w (fun n => (c n).toNat) (k + N₁) >>> (w * k) &&&
      Par.keepAll ⟨w, s, a, b, D⟩ = num w (fun n => (d n).toNat) N₁ := by
    have hlt : ∀ n, (c n).toNat < 2 ^ w := fun n => by
      have := (abs_lt.1 (hclt n)).2
      have hp : (0 : ℤ) < 2 ^ (w - 1) := by positivity
      zify
      rw [Int.ofNat_toNat]
      exact max_lt (by linarith) (by positivity)
    rw [shiftRight_num hlt, show Par.keepAll ⟨w, s, a, b, D⟩ = num w o₂ N₁ * (2 ^ w - 1) by
      rw [← hkeep]; rfl, mask_num hw (fun n => hlt _) hb₂]
    refine sum_congr rfl fun n _ => ?_
    rcases hb n with h | h
    · simp [d, h]
    · simp [d, h]
  obtain ⟨S, hSS⟩ : ∃ S : ℕ, ∑ n ∈ range (k + N₁), |c n| = S :=
    ⟨_, (Int.toNat_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).symm⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∑ n ∈ range N₁, |d n| = R :=
    ⟨_, (Int.toNat_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).symm⟩
  have hRS : R ≤ S := by rw [hSS, hR] at hSd; exact_mod_cast hSd
  have hn : absSum w (num w (fun n => (c n).toNat) (k + N₁)) g Z = S := by
    exact_mod_cast (absSum_spec hw hX hS).trans hSS
  have hkk := H₂.kept (N := N₁) hcount (hSd.trans_lt hS)
  rw [hR] at hkk
  have htrim : ∃ g' X', sgn g' X' = numZ w (fun n => d n / 2 ^ s) N₁ ∧
      Par.trim ⟨w, s, a, b, D⟩ g Z e = ⟨g', X', R >>> s + (2 * a + 1) * (2 * b + 1),
        (e + (S - R)) >>> s + ((2 * a + 1) * (2 * b + 1) + 1)⟩ := by
    obtain ⟨g', X', h₁, h₂⟩ := signed_spec false true
      (num w (fun n => (d n + o₂ n * 2 ^ (w - 1)).toNat) N₁ >>> s &&& num w o₂ N₁ * (2 ^ (w - s) - 1))
      (num w o₂ N₁ <<< (w - 1 - s))
      (fun g X => TM.mk g X (R >>> s + (2 * a + 1) * (2 * b + 1))
        ((e + (S - R)) >>> s + ((2 * a + 1) * (2 * b + 1) + 1)))
    refine ⟨g', X', ?_, ?_⟩
    · rw [h₁, ← H₂.cut hsw]; simp [sub_eq_add_neg]
    · rw [← h₂]
      unfold trim
      simp only [Checker.force_eq]
      rw [hU, hHp]
      change Par.cut _ (_ >>> (w * k) &&& _) (ds w (2 * ds w (_ >>> (w * k) &&& _) +
        ((2 * a + 1) * (2 * b + 1) * 2 ^ (w - 1) + (2 ^ w - 1 - ds w (_ >>> (w * k) &&& _)))) >>> s +
          (2 * a + 1) * (2 * b + 1))
        ((e + (absSum w _ g Z - ds w (2 * ds w (_ >>> (w * k) &&& _) +
        ((2 * a + 1) * (2 * b + 1) * 2 ^ (w - 1) + (2 ^ w - 1 - ds w (_ >>> (w * k) &&& _)))))) >>> s +
          ((2 * a + 1) * (2 * b + 1) + 1)) = _
      rw [hK, hHK, hn]
      rw [show ds w (2 * ds w (num w (fun n => (d n).toNat) N₁) + ((2 * a + 1) * (2 * b + 1) *
        2 ^ (w - 1) + (2 ^ w - 1 - ds w (num w (fun n => (d n + o₂ n * 2 ^ (w - 1)).toNat) N₁)))) = R
          by exact_mod_cast hkk]
      unfold cut
      rw [show Par.keepHigh ⟨w, s, a, b, D⟩ = num w o₂ N₁ * (2 ^ (w - s) - 1) by rw [← hkeep]; rfl,
        show Par.keepBias ⟨w, s, a, b, D⟩ = num w o₂ N₁ <<< (w - 1 - s) by rw [← hkeep]; rfl]
      rfl
  obtain ⟨g', X', hX', htrim⟩ := htrim
  rw [htrim]
  refine ⟨∑ n ∈ range N₁, ((d n / 2 ^ s : ℤ) : ℂ) * Rep.term D t₁ t₂ n, ?_, ?_⟩
  · dsimp only
    rw [hX']
    refine Rep.of_digits (fun n h => hbox n ?_) (H₂.sum_ediv hR hcount)
    by_contra h'
    exact h (by simp [d, h'])
  · dsimp only
    have hp : (0 : ℝ) < 2 ^ s := by positivity
    set z := Par.unit ⟨w, s, a, b, D⟩ t₁ t₂ with hz
    have hzn : ‖z‖ = 2 ^ s := norm_unit T
    have hterm : ∀ n, ‖(c (k + n) : ℂ) * Rep.term D t₁ t₂ (k + n) -
        z * (((d n / 2 ^ s : ℤ) : ℂ) * Rep.term D t₁ t₂ n)‖ ≤ |c (k + n)| - |d n| + o₂ n * 2 ^ s := by
      intro n
      rcases hb n with h | h
      · simp [d, h, Rep.norm_term T.fst T.snd]
      · obtain ⟨h₁, h₂⟩ := hshift n h
        have hdn : d n = c (k + n) := by simp [d, h]
        have : (c (k + n) : ℂ) * Rep.term D t₁ t₂ (k + n) -
            z * (((d n / 2 ^ s : ℤ) : ℂ) * Rep.term D t₁ t₂ n) =
            ((c (k + n) % 2 ^ s : ℤ) : ℂ) * Rep.term D t₁ t₂ (k + n) := by
          have h₃ := congrArg (Int.cast (R := ℂ)) (Int.mul_ediv_add_emod (c (k + n)) (2 ^ s))
          push_cast at h₃
          rw [hdn, ← h₃, hz, Par.unit, Rep.term, Rep.term, h₁, h₂, pow_add, pow_add]
          push_cast
          ring
        rw [this, norm_mul, Rep.norm_term T.fst T.snd, mul_one, hdn, h, Complex.norm_intCast]
        have h₄ := Int.emod_nonneg (c (k + n)) (by positivity : (2 : ℤ) ^ s ≠ 0)
        have h₅ := Int.emod_lt_of_pos (c (k + n)) (by positivity : (0 : ℤ) < 2 ^ s)
        have h₆ : |((c (k + n) % 2 ^ s : ℤ) : ℝ)| ≤ 2 ^ s := by
          rw [abs_of_nonneg (by exact_mod_cast h₄)]; exact_mod_cast h₅.le
        simpa using h₆
    have hsum : ‖(∑ n ∈ range (k + N₁), (c n : ℂ) * Rep.term D t₁ t₂ n) -
        z * ∑ n ∈ range N₁, ((d n / 2 ^ s : ℤ) : ℂ) * Rep.term D t₁ t₂ n‖ ≤
        (S : ℝ) - R + (2 * a + 1) * (2 * b + 1) * 2 ^ s := by
      rw [sum_range_add, mul_sum, add_sub_assoc, ← sum_sub_distrib]
      have hSS' : (S : ℝ) = ∑ n ∈ range k, |(c n : ℝ)| + ∑ n ∈ range N₁, |(c (k + n) : ℝ)| := by
        rw [sum_range_add] at hSS; exact_mod_cast hSS.symm
      have hR' : (R : ℝ) = ∑ n ∈ range N₁, |(d n : ℝ)| := by exact_mod_cast hR.symm
      have hc' : ((2 * a + 1) * (2 * b + 1) : ℝ) = ∑ n ∈ range N₁, (o₂ n : ℝ) := by
        exact_mod_cast hcount.symm
      rw [hSS', hR', hc', sum_mul]
      calc _ ≤ ∑ n ∈ range k, |(c n : ℝ)| +
            ∑ n ∈ range N₁, (|(c (k + n) : ℝ)| - |(d n : ℝ)| + o₂ n * 2 ^ s) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
              rw [norm_mul, Rep.norm_term T.fst T.snd, mul_one, Complex.norm_intCast]
            · exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => by simpa using hterm n)
        _ = _ := by rw [sum_add_distrib, sum_sub_distrib]; ring
    generalize ∑ n ∈ range (k + N₁), (c n : ℂ) * Rep.term D t₁ t₂ n = V at he hsum
    generalize ∑ n ∈ range N₁, ((d n / 2 ^ s : ℤ) : ℂ) * Rep.term D t₁ t₂ n = W at hsum ⊢
    have hfin : ‖f * z - W‖ * 2 ^ s ≤ e + (S - R) + (2 * a + 1) * (2 * b + 1) * 2 ^ s := by
      rw [← hzn, ← norm_mul, show (f * z - W) * z = (f * (z * z) - V) + (V - z * W) by
        ring, hzn]
      linarith [norm_add_le (f * (z * z) - V) (V - z * W)]
    have hdiv : (e : ℝ) + (S - R) < (((e + (S - R)) >>> s : ℕ) + 1 : ℝ) * 2 ^ s := by
      have h' := (Nat.cast_lt (α := ℝ)).2 (lt_shiftRight_mul s (e + (S - R)))
      push_cast [Nat.cast_sub hRS] at h' ⊢
      exact h'
    refine le_of_mul_le_mul_right (hfin.trans ?_) hp
    push_cast at hdiv ⊢
    nlinarith
end Par
end Checker
end

-- Checker.Ops
section
open Finset
namespace Checker
theorem one_le_two_pow_sub {w : ℕ} : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
theorem lt_div_succ_mul (n d : ℕ) (hd : 0 < d) : n < (n / d + 1) * d := by
  rw [mul_comm]; exact Nat.lt_mul_div_succ n hd
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem abs_div_floor (n : ℕ) {d : ℕ} (hd : 0 < d) : |(n : ℝ) / d - (n / d : ℕ)| ≤ (1 : ℕ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (n : ℝ) < ((n / d : ℕ) + 1) * d := by exact_mod_cast lt_div_succ_mul n d hd
  have h₂ : ((n / d : ℕ) * d : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have h₃ := (le_div_iff₀ hd').2 h₂
  have h₄ := (div_le_iff₀ hd').2 h₁.le
  rw [abs_le, Nat.cast_one]
  constructor <;> linarith
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := ble_iff
theorem sel_blt {α : Type} (a b : ℕ) (x y : α) : sel (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · rw [ite_eq_left h, blt_iff.2 h, sel_true]
  · rw [ite_eq_right h, Bool.eq_false_iff.2 (mt blt_iff.1 h), sel_false]
theorem sel_ble {α : Type} (a b : ℕ) (x y : α) : sel (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [ite_eq_left h, ble_iff.2 h, sel_true]
  · rw [ite_eq_right h, Bool.eq_false_iff.2 (mt ble_iff.1 h), sel_false]
namespace Par
variable {P : Par} {t₁ t₂ f f' : ℂ} {p q : TM}
theorem half_pos : 0 < P.half := Nat.two_pow_pos _
theorem Holds.near (h : P.Holds t₁ t₂ p f) (hM : p.M < P.half) : P.Near t₁ t₂ p f :=
  h.resolve_left (by omega)
theorem holds_bad : P.Holds t₁ t₂ P.bad f :=
  Or.inl (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
theorem near_zero : P.Near t₁ t₂ TM.zero 0 := ⟨0, by simpa [TM.zero] using Rep.zero, by simp [TM.zero]⟩
theorem Near.add (h : P.Near t₁ t₂ p f) (h' : P.Near t₁ t₂ q f') :
    P.Near t₁ t₂ (TM.add p q) (f + f') := by
  obtain ⟨g, X, M, e⟩ := p
  obtain ⟨g', X', M', e'⟩ := q
  obtain ⟨v, hv, hf⟩ := h
  obtain ⟨v', hv', hf'⟩ := h'
  obtain ⟨g'', X'', h₁, h₂⟩ := signed_spec g g' X X' fun g X => TM.mk g X (M + M') (e + e')
  change P.Near t₁ t₂ (signed g g' X X' fun g X => TM.mk g X (M + M') (e + e')) _
  rw [h₂]
  refine ⟨v + v', by rw [h₁]; exact hv.add hv', ?_⟩
  push_cast
  rw [show (f + f') * P.unit t₁ t₂ - (v + v') = (f * P.unit t₁ t₂ - v) + (f' * P.unit t₁ t₂ - v') by
    ring]
  exact (norm_add_le _ _).trans (add_le_add hf hf')
theorem add_M : (TM.add p q).M = p.M + q.M := by
  obtain ⟨g, X, M, e⟩ := p
  obtain ⟨g', X', M', e'⟩ := q
  obtain ⟨g'', X'', h₁, h₂⟩ := signed_spec g g' X X' fun g X => TM.mk g X (M + M') (e + e')
  exact congrArg TM.M h₂
theorem Holds.add (h : P.Holds t₁ t₂ p f) (h' : P.Holds t₁ t₂ q f') :
    P.Holds t₁ t₂ (TM.add p q) (f + f') := by
  rcases h with h | h
  · exact Or.inl (by rw [add_M]; omega)
  rcases h' with h' | h'
  · exact Or.inl (by rw [add_M]; omega)
  exact Or.inr (h.add h')
theorem Near.smul (h : P.Near t₁ t₂ p f) (g : Bool) (k : ℕ) :
    P.Near t₁ t₂ (TM.smul g k p) (sgn g k * f) := by
  obtain ⟨g', X, M, e⟩ := p
  obtain ⟨v, hv, hf⟩ := h
  have hk : (sgn g k).natAbs = k := by cases g <;> simp
  refine ⟨sgn g k * v, ?_, ?_⟩
  · have := hv.smul (sgn g k)
    rw [hk] at this
    change Rep _ _ _ _ _ _ (sgn (flip g g') (Nat.mul k X)) (k * M) _
    rw [sgn_flip]; exact this
  · change _ ≤ ((k * e : ℕ) : ℝ)
    rw [mul_assoc, ← mul_sub, norm_mul, Complex.norm_intCast, Nat.cast_mul]
    refine mul_le_mul (le_of_eq ?_) hf (norm_nonneg _) (by positivity)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hk]; simp
theorem Holds.smul (h : P.Holds t₁ t₂ p f) (g : Bool) (k : ℕ) :
    P.Holds t₁ t₂ (TM.smul g k p) (sgn g k * f) := by
  rcases h with h | h
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine Or.inr ⟨0, ?_, ?_⟩
      · obtain ⟨g', X, M, e⟩ := p
        change Rep _ _ _ _ _ _ (sgn (flip g g') (Nat.mul 0 X)) (0 * M) _
        rw [sgn_flip]; cases g <;> simpa using Rep.zero
      · cases g <;> simp
    · exact Or.inl (h.trans (Nat.le_mul_of_pos_left p.M hk))
  · exact Or.inr (h.smul g k)
theorem Holds.neg (h : P.Holds t₁ t₂ p f) : P.Holds t₁ t₂ (TM.smul true 1 p) (-f) := by
  simpa using h.smul true 1
theorem Holds.sub (h : P.Holds t₁ t₂ p f) (h' : P.Holds t₁ t₂ q f') :
    P.Holds t₁ t₂ (TM.add p (TM.smul true 1 q)) (f - f') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem Near.norm_le (T : Torus t₁ t₂) (h : P.Near t₁ t₂ p f) : ‖f‖ * 2 ^ P.s ≤ p.M + p.e := by
  obtain ⟨v, hv, hf⟩ := h
  rw [← norm_unit (P := P) T, ← norm_mul]
  calc _ = ‖(f * P.unit t₁ t₂ - v) + v‖ := by rw [sub_add_cancel]
    _ ≤ _ := by linarith [norm_add_le (f * P.unit t₁ t₂ - v) v, hv.norm_le T.fst T.snd]
set_option maxHeartbeats 1400000 in
theorem Holds.mul (H : P.Good) (T : Torus t₁ t₂) (h : P.Holds t₁ t₂ p f) (h' : P.Holds t₁ t₂ q f') :
    P.Holds t₁ t₂ (P.mul p q) (f * f') := by
  obtain ⟨g, X, M, e⟩ := p
  obtain ⟨g', X', M', e'⟩ := q
  change P.Holds t₁ t₂ (sel (Nat.blt ((M + 1) * (M' + 1)) P.half)
    (P.trim (flip g g') (Nat.mul X X') (e * (M' + e') + M * e')) P.bad) _
  rw [sel_blt]
  split_ifs with hM
  · have h₁ : M < P.half := by nlinarith
    have h₂ : M' < P.half := by nlinarith
    have h₃ : M * M' < P.half := by nlinarith
    have hn := h'.near h₂
    have h₄ := Near.norm_le T hn
    rw [← norm_unit (P := P) T, ← norm_mul] at h₄
    obtain ⟨v, hv, hf⟩ := h.near h₁
    obtain ⟨v', hv', hf'⟩ := hn
    refine Or.inr (trim_spec H T (M := M * M') (v := v * v') ?_ h₃ ?_)
    · have := hv.mul hv'
      rw [← two_mul, ← two_mul, ← mul_assoc, ← mul_assoc] at this
      rw [sgn_flip]; exact this
    · rw [show f * f' * (P.unit t₁ t₂ * P.unit t₁ t₂) - v * v' = (f * P.unit t₁ t₂ - v) *
        (f' * P.unit t₁ t₂) + v * (f' * P.unit t₁ t₂ - v') by ring]
      have h₅ := hv.norm_le T.fst T.snd
      push_cast
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul hf h₄ (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul h₅ hf' (norm_nonneg _) (by positivity)
  · exact holds_bad
theorem near_const (T : Torus t₁ t₂) (g : Bool) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    P.Near t₁ t₂ (P.const g n d) (sgn g n / d) := by
  rw [const, Checker.force_eq]
  set q := n * 2 ^ P.s / d with hq
  have hs : ∀ x : ℕ, sgn g x = sgn g 1 * x := fun x => by cases g <;> simp
  have hn : ‖((sgn g 1 : ℤ) : ℂ)‖ = 1 := by cases g <;> simp
  refine ⟨sgn g q * (t₁ ^ P.a * t₂ ^ P.b), ?_, ?_⟩
  · have := Rep.single (w := P.w) (D := P.D) (t₁ := t₁) (t₂ := t₂) (a := 2 * P.a) (b := 2 * P.b)
      (c := sgn g q) (i := P.a) (j := P.b) (by omega) (by omega)
    convert this using 1
    · change sgn g (q * 2 ^ P.mid) = _
      rw [hs, hs q]; push_cast; rw [mul_assoc]; rfl
    · cases g <;> simp <;> rfl
  · change _ ≤ ((1 : ℕ) : ℝ)
    rw [hs n, hs q, unit, show ((sgn g 1 * (n : ℕ) : ℤ) : ℂ) / d * (2 ^ P.s * (t₁ ^ P.a * t₂ ^ P.b)) -
      ((sgn g 1 * (q : ℕ) : ℤ) : ℂ) * (t₁ ^ P.a * t₂ ^ P.b) =
        (sgn g 1 : ℤ) * ((((n * 2 ^ P.s : ℕ) : ℝ) / d - q : ℝ) : ℂ) * (t₁ ^ P.a * t₂ ^ P.b) by
      push_cast; ring, norm_mul, norm_mul, hn, T.norm, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_div_floor _ hd
theorem holds_const (T : Torus t₁ t₂) (g : Bool) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    P.Holds t₁ t₂ (P.const g n d) (sgn g n / d) := Or.inr (near_const T g n hd)
theorem holds_nat (T : Torus t₁ t₂) (n : ℕ) : P.Holds t₁ t₂ (P.const false n 1) n := by
  simpa using holds_const (P := P) T false n one_pos
theorem holds_err (T : Torus t₁ t₂) (h : P.Holds t₁ t₂ p f) (n : ℕ) {d : ℕ} (hd : 0 < d)
    (h' : ‖f' - f‖ ≤ n / d) : P.Holds t₁ t₂ (P.err n d p) f' := by
  rcases h with h | ⟨v, hv, hf⟩
  · exact Or.inl h
  refine Or.inr ⟨v, hv, ?_⟩
  change _ ≤ ((p.e + (n * 2 ^ P.s / d + 1) : ℕ) : ℝ)
  rw [show f' * P.unit t₁ t₂ - v = (f * P.unit t₁ t₂ - v) + (f' - f) * P.unit t₁ t₂ by ring]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : ((n * 2 ^ P.s : ℕ) : ℝ) < ((n * 2 ^ P.s / d : ℕ) + 1) * d := by
    exact_mod_cast lt_div_succ_mul (n * 2 ^ P.s) d hd
  have h₂ : ‖(f' - f) * P.unit t₁ t₂‖ ≤ (n * 2 ^ P.s / d : ℕ) + 1 := by
    rw [norm_mul, norm_unit T]
    calc _ ≤ (n / d : ℝ) * 2 ^ P.s := by gcongr
      _ = ((n * 2 ^ P.s : ℕ) : ℝ) / d := by push_cast; ring
      _ ≤ _ := (div_le_iff₀ hd').2 h₁.le
  rw [Nat.cast_add]
  push_cast at h₂ ⊢
  exact (norm_add_le _ _).trans (add_le_add hf h₂)
theorem norm_spec (H : P.Good) (T : Torus t₁ t₂) {v : ℂ}
    (hv : Rep P.w P.D t₁ t₂ (2 * P.a) (2 * P.b) (sgn p.g p.X) p.M v) (hM : p.M < P.half) :
    ‖v‖ ≤ P.norm p := by
  rw [norm, sel_blt, ite_eq_left hM]
  exact (hv.size (by have := H.w; omega) (by have := H.D; omega) hM).norm_le T.fst T.snd
theorem Holds.exact (T : Torus t₁ t₂) (h : P.Holds t₁ t₂ p f) :
    ∃ f', P.Holds t₁ t₂ ⟨p.g, p.X, p.M, 0⟩ f' := by
  rcases h with h | ⟨v, hv, -⟩
  · exact ⟨0, Or.inl h⟩
  have hu : P.unit t₁ t₂ ≠ 0 := by rw [← norm_pos_iff, norm_unit T]; positivity
  exact ⟨v / P.unit t₁ t₂, Or.inr ⟨v, hv, by simp [hu]⟩⟩
theorem newton_spec (H : P.Good) (T : Torus t₁ t₂) (h : P.Holds t₁ t₂ p f)
    (h' : ∃ f, P.Holds t₁ t₂ q f ∧ q.e = 0) :
    ∃ f, P.Holds t₁ t₂ (P.newton p q) f ∧ (P.newton p q).e = 0 := by
  obtain ⟨z, hz, -⟩ := h'
  rw [newton, TM.force_eq]
  obtain ⟨f', hf⟩ := (hz.mul H T ((holds_nat T 2).add (h.mul H T hz).neg)).exact T
  exact ⟨f', hf, rfl⟩
theorem Holds.inv (H : P.Good) (T : Torus t₁ t₂) (h : P.Holds t₁ t₂ p f) :
    P.Holds t₁ t₂ (P.inv p) f⁻¹ := by
  rw [Par.inv]
  simp only [Checker.force_eq]
  generalize Nat.mod _ _ = c
  generalize Nat.div (Nat.mul P.one P.one) _ = n
  generalize hz : P.newton p _ = z
  obtain ⟨f', hf, he⟩ : ∃ f, P.Holds t₁ t₂ z f ∧ z.e = 0 := by
    rw [← hz]
    refine newton_spec H T h (newton_spec H T h (newton_spec H T h (newton_spec H T h
      (newton_spec H T h ?_))))
    generalize sel (Nat.ble P.half c) false true = g
    have := near_const (P := P) T g n (d := 2 ^ P.s) (by positivity)
    rw [const, Checker.force_eq, show Nat.div (Nat.mul n P.one) (2 ^ P.s) = n from
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at this
    obtain ⟨f', hf⟩ := Holds.exact T (Or.inr this)
    exact ⟨f', hf, rfl⟩
  have hr := (holds_nat T 1).add (h.mul H T hf).neg
  generalize TM.add _ _ = r at hr ⊢
  rw [sel_blt]
  split_ifs with hd
  swap
  · exact holds_bad
  by_cases hzM : P.half ≤ z.M
  · exact Or.inl hzM
  rw [not_le] at hzM
  obtain ⟨v, hv, hfv⟩ := hf.near hzM
  rw [he, Nat.cast_zero, norm_le_zero_iff, sub_eq_zero] at hfv
  change P.norm r + r.e < 2 ^ P.s at hd
  have hrM : r.M < P.half := by
    by_contra h'
    rw [norm, sel_blt, ite_eq_right h'] at hd
    have : 2 ^ P.s ≤ P.half := Nat.pow_le_pow_right two_pos (Nat.le_sub_one_of_lt H.w)
    omega
  obtain ⟨u, hu, hru⟩ := hr.near hrM
  have hun := norm_spec H T hu hrM
  set d := P.norm r + r.e with hdd
  have hp : (0 : ℝ) < 2 ^ P.s := by positivity
  have hd' : (d : ℝ) < 2 ^ P.s := by exact_mod_cast hd
  have h₁ : ‖1 - f * f'‖ * 2 ^ P.s ≤ d := by
    rw [← norm_unit (P := P) T, ← norm_mul, show (1 - f * f') * P.unit t₁ t₂ =
      ((((1 : ℕ) : ℂ) + -(f * f')) * P.unit t₁ t₂ - u) + u by push_cast; ring, hdd]
    push_cast
    refine (norm_add_le _ _).trans ?_
    push_cast at hru
    linarith
  have h₂ : 2 ^ P.s - d ≤ ‖f * f'‖ * 2 ^ P.s := by
    have : 1 ≤ ‖1 - f * f'‖ + ‖f * f'‖ := by
      simpa using norm_add_le (1 - f * f') (f * f')
    nlinarith
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_mul, norm_zero, zero_mul] at h₂
    linarith
  refine Or.inr ⟨v, hv, ?_⟩
  change _ ≤ ((z.M * d / (2 ^ P.s - d) + 1 : ℕ) : ℝ)
  have h₃ : ‖f⁻¹ * P.unit t₁ t₂ - v‖ * (2 ^ P.s - d) ≤ z.M * d := by
    have hvM := hv.norm_le T.fst T.snd
    calc ‖f⁻¹ * P.unit t₁ t₂ - v‖ * (2 ^ P.s - d)
        ≤ ‖f⁻¹ * P.unit t₁ t₂ - v‖ * (‖f * f'‖ * 2 ^ P.s) := by gcongr
      _ = ‖v‖ * (‖1 - f * f'‖ * 2 ^ P.s) := by
          rw [← mul_assoc, ← mul_assoc, ← norm_mul, ← norm_mul, ← hfv]
          congr 2
          field_simp
      _ ≤ _ := by gcongr
  have hpos : (0 : ℝ) < 2 ^ P.s - d := by linarith
  have hc : ((2 ^ P.s - d : ℕ) : ℝ) = 2 ^ P.s - d := by rw [Nat.cast_sub hd.le]; push_cast; ring
  have h₄ : ((z.M * d : ℕ) : ℝ) < ((z.M * d / (2 ^ P.s - d) : ℕ) + 1) * (2 ^ P.s - d : ℕ) := by
    exact_mod_cast lt_div_succ_mul (z.M * d) (2 ^ P.s - d) (by omega)
  rw [hc] at h₄
  refine le_of_mul_le_mul_right (h₃.trans ?_) hpos
  push_cast at h₄ ⊢
  exact h₄.le
theorem holds_var₁ (H : P.Good) (T : Torus t₁ t₂) :
    P.Holds t₁ t₂ (P.var 1 P.a) ((t₁ + t₁⁻¹) / 2) := by
  have h0 : t₁ ≠ 0 := by rw [← norm_pos_iff, T.fst]; norm_num
  rw [var, sel_ble]
  split_ifs with ha
  swap
  · exact holds_bad
  refine Or.inr ⟨((2 ^ (P.s - 1) : ℕ) : ℤ) * (t₁ ^ (P.a + 1) * t₂ ^ P.b) +
    ((2 ^ (P.s - 1) : ℕ) : ℤ) * (t₁ ^ (P.a - 1) * t₂ ^ P.b), ?_, ?_⟩
  · convert (Rep.single (w := P.w) (D := P.D) (t₁ := t₁) (t₂ := t₂) (a := 2 * P.a) (b := 2 * P.b)
      (c := (2 ^ (P.s - 1) : ℕ)) (i := P.a + 1) (j := P.b) (by omega) (by omega)).add
      (Rep.single (c := (2 ^ (P.s - 1) : ℕ)) (i := P.a - 1) (j := P.b) (by omega) (by omega)) using 1
    · have h₁ : P.mid + P.w * 1 = P.w * (P.a + 1 + P.D * P.b) := by rw [mid]; simp; ring
      have h₂ : P.mid - P.w * 1 = P.w * (P.a - 1 + P.D * P.b) := by
        rw [mid, mul_one]
        obtain ⟨a, ha'⟩ := Nat.exists_eq_add_of_le ha
        rw [ha']
        simp only [Nat.mul_eq, Nat.add_eq]
        rw [show P.w * (1 + a + P.D * P.b) = P.w * (1 + a - 1 + P.D * P.b) + P.w by
          rw [Nat.add_sub_cancel_left]; ring, Nat.add_sub_cancel]
      change ((2 ^ (P.s - 1) * (2 ^ (P.mid + P.w * 1) + 2 ^ (P.mid - P.w * 1)) : ℕ) : ℤ) = _
      rw [h₁, h₂]; push_cast; ring
    · simp only [Int.natAbs_natCast]
      change 2 ^ P.s = _
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel H.s]
  · have hs : (2 : ℂ) ^ P.s = 2 * 2 ^ (P.s - 1) := by rw [← pow_succ', Nat.sub_add_cancel H.s]
    have ha' : t₁ ^ P.a = t₁ ^ (P.a - 1) * t₁ := by rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [unit, hs, pow_succ, ha']
    refine le_of_eq_of_le ?_ (Nat.cast_nonneg _)
    rw [norm_eq_zero]
    push_cast
    field_simp
    ring
theorem holds_var₂ (H : P.Good) (T : Torus t₁ t₂) :
    P.Holds t₁ t₂ (P.var P.D P.b) ((t₂ + t₂⁻¹) / 2) := by
  have h0 : t₂ ≠ 0 := by rw [← norm_pos_iff, T.snd]; norm_num
  rw [var, sel_ble]
  split_ifs with ha
  swap
  · exact holds_bad
  refine Or.inr ⟨((2 ^ (P.s - 1) : ℕ) : ℤ) * (t₁ ^ P.a * t₂ ^ (P.b + 1)) +
    ((2 ^ (P.s - 1) : ℕ) : ℤ) * (t₁ ^ P.a * t₂ ^ (P.b - 1)), ?_, ?_⟩
  · convert (Rep.single (w := P.w) (D := P.D) (t₁ := t₁) (t₂ := t₂) (a := 2 * P.a) (b := 2 * P.b)
      (c := (2 ^ (P.s - 1) : ℕ)) (i := P.a) (j := P.b + 1) (by omega) (by omega)).add
      (Rep.single (c := (2 ^ (P.s - 1) : ℕ)) (i := P.a) (j := P.b - 1) (by omega) (by omega)) using 1
    · have h₁ : P.mid + P.w * P.D = P.w * (P.a + P.D * (P.b + 1)) := by rw [mid]; simp; ring
      have h₂ : P.mid - P.w * P.D = P.w * (P.a + P.D * (P.b - 1)) := by
        rw [mid]
        obtain ⟨b, ha'⟩ := Nat.exists_eq_add_of_le ha
        rw [ha']
        simp only [Nat.mul_eq, Nat.add_eq]
        rw [show P.w * (P.a + P.D * (1 + b)) = P.w * (P.a + P.D * (1 + b - 1)) + P.w * P.D by
          rw [Nat.add_sub_cancel_left]; ring, Nat.add_sub_cancel]
      change ((2 ^ (P.s - 1) * (2 ^ (P.mid + P.w * P.D) + 2 ^ (P.mid - P.w * P.D)) : ℕ) : ℤ) = _
      rw [h₁, h₂]; push_cast; ring
    · simp only [Int.natAbs_natCast]
      change 2 ^ P.s = _
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel H.s]
  · have hs : (2 : ℂ) ^ P.s = 2 * 2 ^ (P.s - 1) := by rw [← pow_succ', Nat.sub_add_cancel H.s]
    have ha' : t₂ ^ P.b = t₂ ^ (P.b - 1) * t₂ := by rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [unit, hs, pow_succ, ha']
    refine le_of_eq_of_le ?_ (Nat.cast_nonneg _)
    rw [norm_eq_zero]
    push_cast
    field_simp
    ring
end Par
end Checker
end

-- Checker.Values
section
open Finset
noncomputable section
namespace Checker
namespace Env
variable {α β : Type} {R : α → β → Prop} {z : α} {z' : β}
inductive Rel (R : α → β → Prop) : Env α → Env β → Prop
  | nil : Rel R .nil .nil
  | leaf {t : α} {t' : β} (h : R t t') : Rel R (.leaf t) (.leaf t')
  | node {w x y z : Env α} {w' x' y' z' : Env β} (hw : Rel R w w') (hx : Rel R x x')
      (hy : Rel R y y') (hz : Rel R z z') : Rel R (.node w x y z) (.node w' x' y' z')
theorem Rel.get (hz : R z z') (p : Path) : ∀ {E : Env α} {E' : Env β}, Rel R E E' →
    R (E.get z p) (E'.get z' p) := by
  induction p with
  | e => intro E E' h; cases h <;> assumption
  | w p ih | x p ih | y p ih | z p ih => intro E E' h; cases h <;> apply ih <;> first | exact .nil | assumption
theorem Rel.set {t : α} {t' : β} (ht : R t t') (p : Path) : ∀ {E : Env α} {E' : Env β}, Rel R E E' →
    Rel R (E.set p t) (E'.set p t') := by
  induction p with
  | e => intro E E' _; exact .leaf ht
  | w p ih =>
    intro E E' h; cases h
    · exact .node (ih .nil) .nil .nil .nil
    · exact .node (ih .nil) .nil .nil .nil
    · rename_i hw hx hy hz; exact .node (ih hw) hx hy hz
  | x p ih =>
    intro E E' h; cases h
    · exact .node .nil (ih .nil) .nil .nil
    · exact .node .nil (ih .nil) .nil .nil
    · rename_i hw hx hy hz; exact .node hw (ih hx) hy hz
  | y p ih =>
    intro E E' h; cases h
    · exact .node .nil .nil (ih .nil) .nil
    · exact .node .nil .nil (ih .nil) .nil
    · rename_i hw hx hy hz; exact .node hw hx (ih hy) hz
  | z p ih =>
    intro E E' h; cases h
    · exact .node .nil .nil .nil (ih .nil)
    · exact .node .nil .nil .nil (ih .nil)
    · rename_i hw hx hy hz; exact .node hw hx hy (ih hz)
end Env
def Ex.value (E : Env ℝ) : Ex → ℝ
  | .ref p => E.get 0 p
  | .const g n d => sgn g n / d
  | .add a b => a.value E + b.value E
  | .smul g k a => sgn g k * a.value E
  | .mul a b => a.value E * b.value E
  | .inv a => (a.value E)⁻¹
def runValue (l : List (Path × Ex)) (E : Env ℝ) : Env ℝ :=
  l.foldl (fun E d => E.set d.1 (d.2.value E)) E
def storeValue (l : List ℝ) (ps : List Path) : Env ℝ :=
  (ps.zip l).foldl (fun E d => E.set d.1 d.2) .nil
namespace Par
variable {P : Par} {t₁ t₂ : ℂ}
def Enc (P : Par) (t₁ t₂ : ℂ) (p : TM) (f : ℝ) : Prop := P.Holds t₁ t₂ p f
variable {p q : TM} {f f' : ℝ}
theorem Holds.enc {g : ℂ} (h : P.Holds t₁ t₂ p g) (hg : g = f) : P.Enc t₁ t₂ p f := by
  subst hg; exact h
theorem enc_zero : P.Enc t₁ t₂ TM.zero 0 :=
  Holds.enc (Or.inr near_zero) (by simp)
theorem Enc.add (h : P.Enc t₁ t₂ p f) (h' : P.Enc t₁ t₂ q f') : P.Enc t₁ t₂ (TM.add p q) (f + f') :=
  (Holds.add h h').enc (by push_cast; rfl)
theorem Enc.smul (h : P.Enc t₁ t₂ p f) (g : Bool) (k : ℕ) :
    P.Enc t₁ t₂ (TM.smul g k p) (sgn g k * f) := (Holds.smul h g k).enc (by push_cast; rfl)
theorem Enc.mul (H : P.Good) (T : Torus t₁ t₂) (h : P.Enc t₁ t₂ p f) (h' : P.Enc t₁ t₂ q f') :
    P.Enc t₁ t₂ (P.mul p q) (f * f') := (Holds.mul H T h h').enc (by push_cast; rfl)
theorem Enc.inv (H : P.Good) (T : Torus t₁ t₂) (h : P.Enc t₁ t₂ p f) : P.Enc t₁ t₂ (P.inv p) f⁻¹ :=
  (Holds.inv H T h).enc (by push_cast; rfl)
theorem enc_const (T : Torus t₁ t₂) (g : Bool) (n d : ℕ) :
    P.Enc t₁ t₂ (P.const g n d) (sgn g n / d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Or.inr ⟨0, ?_, by simp⟩
    rw [const, Checker.force_eq]
    have : Nat.div (Nat.mul n P.one) 0 = 0 := Nat.div_zero _
    rw [this]
    cases g <;> simpa using Rep.zero
  · exact (holds_const T g n hd).enc (by push_cast; rfl)
theorem eval_spec (H : P.Good) (T : Torus t₁ t₂) {E : Env TM} {E' : Env ℝ}
    (h : Env.Rel (P.Enc t₁ t₂) E E') (x : Ex) : P.Enc t₁ t₂ (x.eval P E) (x.value E') := by
  induction x with
  | ref p => exact h.get enc_zero p
  | const g n d => exact enc_const T g n d
  | add a b ha hb => exact Enc.add ha hb
  | smul g k a ha => exact Enc.smul ha g k
  | mul a b ha hb => exact Enc.mul H T ha hb
  | inv a ha => exact Enc.inv H T ha
theorem run_spec (H : P.Good) (T : Torus t₁ t₂) (l : List (Path × Ex)) :
    ∀ {E : Env TM} {E' : Env ℝ}, Env.Rel (P.Enc t₁ t₂) E E' →
      Env.Rel (P.Enc t₁ t₂) (run P l E) (runValue l E') := by
  induction l with
  | nil => intro E E' h; exact h
  | cons d l ih =>
    intro E E' h
    change Env.Rel _ ((d.2.eval P E).force fun t => run P l (E.set d.1 t)) _
    rw [TM.force_eq]
    exact ih (h.set (eval_spec H T h d.2) d.1)
theorem store_spec {l : List TM} {l' : List ℝ} (h : List.Forall₂ (P.Enc t₁ t₂) l l') :
    ∀ (ps : List Path) {E : Env TM} {E' : Env ℝ}, Env.Rel (P.Enc t₁ t₂) E E' →
      Env.Rel (P.Enc t₁ t₂) (store l ps E) ((ps.zip l').foldl (fun E d => E.set d.1 d.2) E') := by
  induction h with
  | nil => intro ps E E' h; rw [List.zip_nil_right]; exact h
  | @cons t t' l l' ht _ ih =>
    intro ps E E' h
    cases ps with
    | nil => exact h
    | cons p ps =>
      change Env.Rel _ (t.force fun t => store l ps (E.set p t)) _
      rw [TM.force_eq]
      exact ih ps (h.set ht p)
end Par
end Checker
end
end

-- Checker.Squares
section
open Finset
noncomputable section
namespace Checker
section
variable {w D d₁ d₂ : ℕ} {t₁ t₂ : ℂ}
theorem exists_real {t : ℂ} (ht : ‖t‖ = 1) (k : ℕ) : ∃ r : ℝ, t ^ k + (t ^ k)⁻¹ = r := by
  have h : ‖t ^ k‖ = 1 := by simp [ht]
  refine ⟨2 * (t ^ k).re, ?_⟩
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h, one_pow, inv_one, Complex.ofReal_one, mul_one,
    Complex.add_conj]
theorem rep_cheb₁ (T : Torus t₁ t₂) {k : ℕ} (hk : k ≤ d₁) : ∃ r : ℝ,
    Rep w D t₁ t₂ (2 * d₁) 0 (cheb w d₁ k) 2 (t₁ ^ d₁ * r) := by
  obtain ⟨r, hr⟩ := exists_real T.fst k
  have h0 : t₁ ≠ 0 := by rw [← norm_pos_iff, T.fst]; norm_num
  refine ⟨r, ?_⟩
  convert (Rep.single (w := w) (D := D) (t₁ := t₁) (t₂ := t₂) (a := 2 * d₁) (b := 0) (c := 1)
    (i := d₁ - k) (j := 0) (by omega) le_rfl).add
    (Rep.single (c := 1) (i := d₁ + k) (j := 0) (by omega) le_rfl) using 1
  · simp [cheb]
  · rfl
  · rw [← hr, pow_add]
    have : t₁ ^ d₁ = t₁ ^ (d₁ - k) * t₁ ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [this]; field_simp; push_cast; ring
theorem rep_cheb₂ (T : Torus t₁ t₂) {k : ℕ} (hk : k ≤ d₂) : ∃ r : ℝ,
    Rep w D t₁ t₂ 0 (2 * d₂) (cheb (w * D) d₂ k) 2 (t₂ ^ d₂ * r) := by
  obtain ⟨r, hr⟩ := exists_real T.snd k
  have h0 : t₂ ≠ 0 := by rw [← norm_pos_iff, T.snd]; norm_num
  refine ⟨r, ?_⟩
  convert (Rep.single (w := w) (D := D) (t₁ := t₁) (t₂ := t₂) (a := 0) (b := 2 * d₂) (c := 1)
    (i := 0) (j := d₂ - k) le_rfl (by omega)).add
    (Rep.single (c := 1) (i := 0) (j := d₂ + k) le_rfl (by omega)) using 1
  · simp [cheb, mul_assoc]
  · rfl
  · rw [← hr, pow_add]
    have : t₂ ^ d₂ = t₂ ^ (d₂ - k) * t₂ ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [this]; field_simp; push_cast; ring
def innerRest (l : List (ℕ × ℕ)) (x : ℕ) : ℕ := l.foldl (fun x c => x >>> c.1) x
def innerSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | c :: l, x => x % 2 ^ c.1 * c.2 + innerSum l (x >>> c.1)
theorem inner_eq {α : Type} (l : List (ℕ × ℕ)) : ∀ (x s : ℕ) (k : ℕ → ℕ → α),
    inner l x s k = k (innerRest l x) (s + innerSum l x) := by
  induction l with
  | nil => intro x s k; rfl
  | cons c l ih =>
    intro x s k
    obtain ⟨q, z⟩ := c
    change force (x >>> q) (fun y => force (s + x % 2 ^ q * z) fun s => inner l y s k) = _
    rw [force_eq, force_eq, ih]
    simp only [innerRest, innerSum, List.foldl_cons, add_assoc]
def innerMid (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ t => t + 2 ^ (d.1 - 1) * d.2) l
def innerHeight (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ t => t + 2 ^ (d.1 - 1)) l
theorem abs_digit_le {q x : ℕ} (hq : 1 ≤ q) :
    (((x % 2 ^ q : ℕ) : ℤ) - (2 ^ (q - 1) : ℕ)).natAbs ≤ 2 ^ (q - 1) := by
  have h₁ : x % 2 ^ q < 2 ^ q := Nat.mod_lt _ (by positivity)
  have h₂ : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hq]
  omega
theorem rep_inner (T : Torus t₁ t₂) (l : List (ℕ × ℕ))
    (hl : ∀ c ∈ l, 1 ≤ c.1 ∧ ∃ k ≤ d₁, c.2 = cheb w d₁ k) : ∀ x : ℕ, ∃ r : ℝ,
    Rep w D t₁ t₂ (2 * d₁) 0 (innerSum l x - innerMid l) (2 * innerHeight l) (t₁ ^ d₁ * r) := by
  induction l with
  | nil => intro x; exact ⟨0, by simpa [innerSum, innerMid, innerHeight] using Rep.zero⟩
  | cons c l ih =>
    intro x
    obtain ⟨hq, k, hk, hc⟩ := hl c (by simp)
    obtain ⟨r, hr⟩ := ih (fun c hc => hl c (by simp [hc])) (x >>> c.1)
    obtain ⟨r', hr'⟩ := rep_cheb₁ (w := w) (D := D) T hk
    refine ⟨r + ((((x % 2 ^ c.1 : ℕ) : ℤ) - (2 ^ (c.1 - 1) : ℕ) : ℤ) : ℝ) * r', ?_⟩
    have h := hr.add (hr'.smul (((x % 2 ^ c.1 : ℕ) : ℤ) - (2 ^ (c.1 - 1) : ℕ)))
    have hM : (2 * innerHeight l + (((x % 2 ^ c.1 : ℕ) : ℤ) - (2 ^ (c.1 - 1) : ℕ)).natAbs * 2) ≤
        2 * innerHeight (c :: l) := by
      have := abs_digit_le (x := x) hq
      change _ ≤ 2 * (innerHeight l + 2 ^ (c.1 - 1))
      omega
    convert h.mono le_rfl le_rfl hM using 1
    · change ((x % 2 ^ c.1 * c.2 + innerSum l (x >>> c.1) : ℕ) : ℤ) -
        ((innerMid l + 2 ^ (c.1 - 1) * c.2 : ℕ) : ℤ) = _
      rw [hc]; push_cast; ring
    · push_cast; ring
def decodeSum : Digits → ℕ → ℕ
  | [], _ => 0
  | c :: l, x => innerSum c.2 x * c.1 + decodeSum l (innerRest c.2 x)
theorem decode_eq (l : Digits) : ∀ x s : ℕ, decode l x s = s + decodeSum l x := by
  induction l with
  | nil => intro x s; rfl
  | cons c l ih =>
    intro x s
    change inner c.2 x 0 (fun y t => decode l y (s + t * c.1)) = _
    rw [inner_eq, ih, zero_add, decodeSum, add_assoc]
def Digits.Good (l : Digits) (w D d₁ d₂ : ℕ) : Prop :=
  ∀ c ∈ l, (∃ k ≤ d₂, c.1 = cheb (w * D) d₂ k) ∧ ∀ e ∈ c.2, 1 ≤ e.1 ∧ ∃ k ≤ d₁, e.2 = cheb w d₁ k
theorem rep_decode (T : Torus t₁ t₂) (l : Digits) (hl : l.Good w D d₁ d₂) : ∀ x : ℕ, ∃ r : ℝ,
    Rep w D t₁ t₂ (2 * d₁) (2 * d₂) (decodeSum l x - middle l) (4 * height l)
      (t₁ ^ d₁ * t₂ ^ d₂ * r) := by
  induction l with
  | nil => intro x; exact ⟨0, by simpa [decodeSum, middle, height] using Rep.zero⟩
  | cons c l ih =>
    intro x
    obtain ⟨⟨k, hk, hc⟩, hi⟩ := hl c (by simp)
    obtain ⟨r, hr⟩ := ih (fun c hc => hl c (by simp [hc])) (innerRest c.2 x)
    obtain ⟨r₁, hr₁⟩ := rep_inner (D := D) T c.2 hi x
    obtain ⟨r₂, hr₂⟩ := rep_cheb₂ (w := w) (D := D) T hk
    refine ⟨r + r₁ * r₂, ?_⟩
    have h := hr₁.mul hr₂
    rw [add_zero, zero_add] at h
    have hM : 4 * height l + 2 * innerHeight c.2 * 2 = 4 * height (c :: l) := by
      change _ = 4 * (height l + innerHeight c.2); ring
    have h := hr.add h
    rw [hM] at h
    convert h using 1
    · change ((innerSum c.2 x * c.1 + decodeSum l (innerRest c.2 x) : ℕ) : ℤ) -
        ((middle l + innerMid c.2 * c.1 : ℕ) : ℤ) = _
      rw [hc]; push_cast; ring
    · push_cast; ring
def IsCol (w D d₁ d₂ h : ℕ) (t₁ t₂ : ℂ) (c : Bool × ℕ) (r : ℝ) : Prop :=
  Rep w D t₁ t₂ (2 * d₁) (2 * d₂) (sgn c.1 c.2) h (t₁ ^ d₁ * t₂ ^ d₂ * r)
theorem mkRow_spec (T : Torus t₁ t₂) (l : Digits) (hl : l.Good w D d₁ d₂) (x : List ℕ) :
    ∃ r, List.Forall₂ (IsCol w D d₁ d₂ (4 * height l) t₁ t₂) (mkRow l (middle l) x) r := by
  induction x with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := rep_decode T l hl x
    obtain ⟨g', X', h₁, h₂⟩ := signed_spec false true (decode l x 0) (middle l)
      fun g X => (g, X) :: mkRow l (middle l) xs
    refine ⟨s :: r, ?_⟩
    change List.Forall₂ _ (signed false true (decode l x 0) (middle l)
      fun g X => (g, X) :: mkRow l (middle l) xs) _
    rw [h₂]
    refine .cons ?_ hr
    change Rep _ _ _ _ _ _ (sgn g' X') _ _
    rw [h₁, decode_eq, zero_add, sgn_false, sgn_true, ← sub_eq_add_neg]
    exact hs
def dotV (l m : List ℝ) : ℝ := (List.zipWith (· * ·) l m).sum
theorem dot_spec {α : Type} {h : ℕ} {l : List (Bool × ℕ)} {r : List ℝ}
    (hl : List.Forall₂ (IsCol w D d₁ d₂ h t₁ t₂) l r) :
    ∀ {m : List (Bool × ℕ)} {s : List ℝ}, List.Forall₂ (IsCol w D d₁ d₂ h t₁ t₂) m s →
    ∀ {g : Bool} {X M : ℕ} {v : ℝ} (k : Bool → ℕ → α),
      Rep w D t₁ t₂ (4 * d₁) (4 * d₂) (sgn g X) M (t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * v) →
    ∃ g' X', dot l m g X k = k g' X' ∧ Rep w D t₁ t₂ (4 * d₁) (4 * d₂) (sgn g' X')
      (M + h * h * l.length) (t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * (v + dotV r s : ℝ)) := by
  induction hl with
  | nil =>
    intro m s _ g X M v k hX
    exact ⟨g, X, rfl, by simpa [dotV] using hX⟩
  | @cons c a l r hc _ ih =>
    intro m s hm g X M v k hX
    cases hm with
    | nil => exact ⟨g, X, rfl, by simpa [dotV] using hX.mono le_rfl le_rfl (Nat.le_add_right _ _)⟩
    | @cons c' a' m s hc' hm =>
      obtain ⟨g₁, X₁⟩ := c
      obtain ⟨g₂, X₂⟩ := c'
      obtain ⟨g₃, X₃, h₁, h₂⟩ := signed_spec g (flip g₁ g₂) X (Nat.mul X₁ X₂)
        fun g X => dot l m g X k
      have h' := hX.add ((Rep.mul hc hc').mono (a' := 4 * d₁) (b' := 4 * d₂) (by omega) (by omega) le_rfl)
      rw [← sgn_flip, ← h₁, show (t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * (v : ℂ) + t₁ ^ d₁ * t₂ ^ d₂ * a *
        (t₁ ^ d₁ * t₂ ^ d₂ * a')) = t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * ((v + a * a' : ℝ) : ℂ) by
          push_cast; ring] at h'
      obtain ⟨g', X', h₃, h₄⟩ := ih hm k h'
      refine ⟨g', X', ?_, ?_⟩
      · change signed g (flip g₁ g₂) X (Nat.mul X₁ X₂) (fun g X => dot l m g X k) = _
        rw [h₂, h₃]
      · convert h₄ using 1
        · rw [List.length_cons]; ring
        · simp only [dotV, List.zipWith_cons_cons, List.sum_cons]; push_cast; ring
end
end Checker
end
end

-- Checker.Blocks
section
open Finset
noncomputable section
namespace Checker
def squaresV : List (List ℝ) → List (List ℝ) → List ℝ → List ℝ
  | [], _, rest => rest
  | x :: l, done, rest =>
    done.map (fun y => 2 * dotV x y) ++ dotV x x :: squaresV l (done ++ [x]) rest
def blocksV (l : List (List (List ℝ))) : List ℝ := l.foldr (fun b r => squaresV b [] r) []
section
variable {w D d₁ d₂ : ℕ} {t₁ t₂ : ℂ}
def IsSq (w D d₁ d₂ : ℕ) (t₁ t₂ : ℂ) (t : TM) (r : ℝ) : Prop :=
  Rep w D t₁ t₂ (4 * d₁) (4 * d₂) (sgn t.g t.X) t.M (t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * r)
theorem sharp_spec (hw : 0 < w) (hD : 4 * d₁ < D) {M : ℕ} {g : Bool} {X : ℕ} {r : ℝ}
    (h : Rep w D t₁ t₂ (4 * d₁) (4 * d₂) (sgn g X) M (t₁ ^ (2 * d₁) * t₂ ^ (2 * d₂) * r)) :
    IsSq w D d₁ d₂ t₁ t₂ (sharp w (ones w D (4 * d₁ + 1) (4 * d₂ + 1)) M g X) r := by
  change Rep _ _ _ _ _ _ (sgn g X) (sel (Nat.blt M (2 ^ (w - 1))) _ M) _
  rw [sel_blt]
  split_ifs with hM
  · exact h.size hw hD hM
  · exact h
theorem IsSq.double {t : TM} {r : ℝ} (h : IsSq w D d₁ d₂ t₁ t₂ t r) :
    IsSq w D d₁ d₂ t₁ t₂ (TM.smul false 2 t) (2 * r) := by
  obtain ⟨g, X, M, e⟩ := t
  have := Rep.smul h 2
  change Rep _ _ _ _ _ _ (sgn (flip false g) (Nat.mul 2 X)) (2 * M) _
  rw [sgn_flip]
  convert this using 1
  · rfl
  · rfl
  · push_cast; ring
abbrev Rows (w D d₁ d₂ h : ℕ) (t₁ t₂ : ℂ) : List (List (Bool × ℕ)) → List (List ℝ) → Prop :=
  List.Forall₂ (List.Forall₂ (IsCol w D d₁ d₂ h t₁ t₂))
theorem product_spec (hw : 0 < w) (hD : 4 * d₁ < D) {h : ℕ} {x y : List (Bool × ℕ)} {r s : List ℝ}
    (hx : List.Forall₂ (IsCol w D d₁ d₂ h t₁ t₂) x r) (hy : List.Forall₂ (IsCol w D d₁ d₂ h t₁ t₂) y s) :
    IsSq w D d₁ d₂ t₁ t₂
      (dot x y false 0 (sharp w (ones w D (4 * d₁ + 1) (4 * d₂ + 1)) (h * h * x.length)))
      (dotV r s) := by
  obtain ⟨g', X', h₁, h₂⟩ := dot_spec hx hy (g := false) (X := 0) (M := 0) (v := 0)
    (sharp w (ones w D (4 * d₁ + 1) (4 * d₂ + 1)) (h * h * x.length)) (by simpa using Rep.zero)
  rw [h₁]
  rw [zero_add, zero_add] at h₂
  exact sharp_spec hw hD h₂
theorem rowSquares_spec (hw : 0 < w) (hD : 4 * d₁ < D) {h : ℕ} {x : List (Bool × ℕ)} {r : List ℝ}
    (hx : List.Forall₂ (IsCol w D d₁ d₂ h t₁ t₂) x r) {done : List (List (Bool × ℕ))}
    {done' : List (List ℝ)} (hd : Rows w D d₁ d₂ h t₁ t₂ done done') {rest : List TM} {rest' : List ℝ}
    (hr : List.Forall₂ (IsSq w D d₁ d₂ t₁ t₂) rest rest') :
    List.Forall₂ (IsSq w D d₁ d₂ t₁ t₂)
      (rowSquares w (ones w D (4 * d₁ + 1) (4 * d₂ + 1)) (h * h * x.length) x done rest)
      (done'.map (fun y => 2 * dotV r y) ++ dotV r r :: rest') := by
  induction hd with
  | nil => exact .cons (product_spec hw hD hx hx) hr
  | cons hy _ ih => exact .cons (product_spec hw hD hx hy).double ih
theorem squares_spec (hw : 0 < w) (hD : 4 * d₁ < D) {h : ℕ} {l : List (List (Bool × ℕ))}
    {l' : List (List ℝ)} (hl : Rows w D d₁ d₂ h t₁ t₂ l l') {rest : List TM} {rest' : List ℝ}
    (hr : List.Forall₂ (IsSq w D d₁ d₂ t₁ t₂) rest rest') :
    ∀ {done : List (List (Bool × ℕ))} {done' : List (List ℝ)}, Rows w D d₁ d₂ h t₁ t₂ done done' →
    List.Forall₂ (IsSq w D d₁ d₂ t₁ t₂)
      (squares w (ones w D (4 * d₁ + 1) (4 * d₂ + 1)) (h * h) l rest done) (squaresV l' done' rest') := by
  induction hl with
  | nil => intro _ _ _; exact hr
  | @cons x r l l' hx _ ih =>
    intro done done' hd
    change List.Forall₂ _ (force (h * h * x.length) fun M => rowSquares w _ M x done
      (squares w _ (h * h) l rest (done ++ [x]))) _
    rw [force_eq]
    exact rowSquares_spec hw hD hx hd (ih (List.rel_append hd (.cons hx .nil)))
theorem blocks_spec (T : Torus t₁ t₂) (hw : 0 < w) (hD : 4 * d₁ < D) (l : Digits)
    (hl : l.Good w D d₁ d₂) (blocks : List (List (List ℕ))) :
    ∃ v : List (List (List ℝ)), v.map List.length = blocks.map List.length ∧
      List.Forall₂ (IsSq w D d₁ d₂ t₁ t₂)
        (List.rec (motive := fun _ => List TM) [] (fun b _ r =>
          squares w (ones w D (4 * d₁ + 1) (4 * d₂ + 1)) (16 * (height l * height l))
            (b.map (mkRow l (middle l))) r []) blocks) (blocksV v) := by
  induction blocks with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons b bs ih =>
    obtain ⟨v, hv, hs⟩ := ih
    have hb : ∃ r, Rows w D d₁ d₂ (4 * height l) t₁ t₂ (b.map (mkRow l (middle l))) r ∧
        r.length = b.length := by
      induction b with
      | nil => exact ⟨[], .nil, rfl⟩
      | cons x b ih =>
        obtain ⟨r, hr, hn⟩ := ih
        obtain ⟨s, hs⟩ := mkRow_spec T l hl x
        exact ⟨s :: r, .cons hs hr, by simp [hn]⟩
    obtain ⟨r, hr, hn⟩ := hb
    refine ⟨r :: v, by simp [hv, hn], ?_⟩
    have := squares_spec hw hD hr hs .nil
    rw [show 4 * height l * (4 * height l) = 16 * (height l * height l) by ring] at this
    exact this
end
namespace Shape
def fillV : Shape → List ℝ → Env ℝ × List ℝ
  | nil, l => (.nil, l)
  | leaf, [] => (.nil, [])
  | leaf, t :: l => (.leaf t, l)
  | node w x y z, l =>
    let a := w.fillV l
    let b := x.fillV a.2
    let c := y.fillV b.2
    let d := z.fillV c.2
    (.node a.1 b.1 c.1 d.1, d.2)
theorem fill_spec {R : TM → ℝ → Prop} (s : Shape) : ∀ {α : Type} {l : List TM} {l' : List ℝ},
    List.Forall₂ R l l' → ∀ k : Env TM → List TM → α, ∃ E r, s.fill l k = k E r ∧
      Env.Rel R E (s.fillV l').1 ∧ List.Forall₂ R r (s.fillV l').2 := by
  induction s with
  | nil => intro α l l' h k; exact ⟨.nil, l, rfl, .nil, h⟩
  | leaf =>
    intro α l l' h k
    cases h with
    | nil => exact ⟨.nil, [], rfl, .nil, .nil⟩
    | @cons t _ l _ ht h =>
      refine ⟨.leaf t, l, ?_, .leaf ht, h⟩
      change (t.force fun t => k (.leaf t) l) = _
      rw [TM.force_eq]
  | node w x y z hw hx hy hz =>
    intro α l l' h k
    obtain ⟨W, r₁, e₁, h₁, h⟩ := hw h fun W l => x.fill l fun X l => y.fill l fun Y l =>
      z.fill l fun Z l => k (.node W X Y Z) l
    obtain ⟨X, r₂, e₂, h₂, h⟩ := hx h fun X l => y.fill l fun Y l =>
      z.fill l fun Z l => k (.node W X Y Z) l
    obtain ⟨Y, r₃, e₃, h₃, h⟩ := hy h fun Y l => z.fill l fun Z l => k (.node W X Y Z) l
    obtain ⟨Z, r₄, e₄, h₄, h⟩ := hz h fun Z l => k (.node W X Y Z) l
    exact ⟨.node W X Y Z, r₄, (e₁.trans e₂).trans (e₃.trans e₄), .node h₁ h₂ h₃ h₄, h⟩
def paths : Shape → List Path
  | nil => []
  | leaf => [.e]
  | node w x y z => w.paths.map .w ++ (x.paths.map .x ++ (y.paths.map .y ++ z.paths.map .z))
end Shape
theorem dotV_append (l a b : List ℝ) : dotV l (a ++ b) = dotV l a + dotV (l.drop a.length) b := by
  induction a generalizing l with
  | nil => simp [dotV]
  | cons x a ih =>
    cases l with
    | nil => simp [dotV]
    | cons y l =>
      have := ih l
      simp only [dotV, List.cons_append, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
        List.drop_succ_cons] at this ⊢
      rw [this, add_assoc]
theorem Shape.fillV_snd (s : Shape) : ∀ l : List ℝ, (s.fillV l).2 = l.drop s.paths.length := by
  induction s with
  | nil => intro l; rfl
  | leaf => intro l; cases l <;> rfl
  | node w x y z hw hx hy hz =>
    intro l
    simp only [fillV, hw, hx, hy, hz, List.drop_drop, paths, List.length_append, List.length_map]
    congr 1; ring
theorem Shape.sum_fill (s : Shape) : ∀ (l : List ℝ) (f : Path → ℝ),
    (s.paths.map fun p => (s.fillV l).1.get 0 p * f p).sum = dotV l (s.paths.map f) := by
  induction s with
  | nil => intro l f; simp [paths, dotV]
  | leaf => intro l f; cases l <;> simp [paths, dotV, fillV, Env.get, Env.val]
  | node w x y z hw hx hy hz =>
    intro l f
    simp only [paths, List.map_append, List.map_map, List.sum_append, dotV_append, List.length_map]
    rw [← hw, ← fillV_snd, ← hx, ← fillV_snd, ← hy, ← fillV_snd, ← hz]
    rfl
theorem Shape.get_fill (s : Shape) : ∀ (l : List ℝ) (p : Path), p ∉ s.paths →
    (s.fillV l).1.get 0 p = 0 := by
  have hnil : ∀ p : Path, (Env.nil : Env ℝ).get 0 p = 0 := fun p => by
    induction p with
    | e => rfl
    | w p ih | x p ih | y p ih | z p ih => exact ih
  induction s with
  | nil => intro l p _; exact hnil p
  | leaf =>
    intro l p hp
    cases p with
    | e => exact absurd (by simp [paths]) hp
    | w p | x p | y p | z p => cases l <;> exact hnil p
  | node w x y z hw hx hy hz =>
    intro l p hp
    simp only [paths, List.mem_append, List.mem_map, not_or, not_exists, not_and] at hp
    cases p with
    | e => rfl
    | w p => exact hw _ p fun h => hp.1 p h rfl
    | x p => exact hx _ p fun h => hp.2.1 p h rfl
    | y p => exact hy _ p fun h => hp.2.2.1 p h rfl
    | z p => exact hz _ p fun h => hp.2.2.2 p h rfl
theorem Shape.nodup (s : Shape) : s.paths.Nodup := by
  induction s with
  | nil => simp [paths]
  | leaf => simp [paths]
  | node w x y z hw hx hy hz =>
    simp only [paths, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨hw.map fun _ _ h => by injection h, ⟨hx.map fun _ _ h => by injection h,
      ⟨hy.map fun _ _ h => by injection h, hz.map fun _ _ h => by injection h, ?_⟩, ?_⟩, ?_⟩
    · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ h; cases h
    · rintro _ ⟨a, _, rfl⟩ _ (⟨b, _, rfl⟩ | ⟨b, _, rfl⟩) h <;> cases h
    · rintro _ ⟨a, _, rfl⟩ _ (⟨b, _, rfl⟩ | ⟨b, _, rfl⟩ | ⟨b, _, rfl⟩) h <;> cases h
end Checker
end
end

-- Checker.Rules
section
noncomputable section
namespace Checker
def Path.beq : Path → Path → Bool
  | .e, q => match q with | .e => true | _ => false
  | .w p, q => match q with | .w q => p.beq q | _ => false
  | .x p, q => match q with | .x q => p.beq q | _ => false
  | .y p, q => match q with | .y q => p.beq q | _ => false
  | .z p, q => match q with | .z q => p.beq q | _ => false
def eqb : Bool → Bool → Bool
  | true, b => b
  | false, b => !b
def Ex.beq : Ex → Ex → Bool
  | .ref p, y => match y with | .ref q => p.beq q | _ => false
  | .const g n d, y => match y with
    | .const g' n' d' => Nat.beq n n' && (Nat.beq d d' && eqb g g')
    | _ => false
  | .add a b, y => match y with | .add a' b' => a.beq a' && b.beq b' | _ => false
  | .smul g k a, y => match y with
    | .smul g' k' a' => Nat.beq k k' && (eqb g g' && a.beq a')
    | _ => false
  | .mul a b, y => match y with | .mul a' b' => a.beq a' && b.beq b' | _ => false
  | .inv a, y => match y with | .inv a' => a.beq a' | _ => false
def lowest (g : Bool) (n d : Nat) : Ex :=
  force (Nat.gcd n d) fun k => force (Nat.div n k) fun n => force (Nat.div d k) fun d => .const g n d
namespace Ex
def plus : Ex → Ex → Ex
  | .const g n d, b => match b with
    | .const g' n' d' => sel (Nat.beq (Nat.mul d d') 0) (.add (.const g n d) (.const g' n' d'))
        (signed g g' (Nat.mul n d') (Nat.mul n' d) fun g n => lowest g n (Nat.mul d d'))
    | b => sel (Nat.beq n 0) b (.add b (.const g n d))
  | a, b => match b with
    | .const g' n' d' => sel (Nat.beq n' 0) a (.add a (.const g' n' d'))
    | b => .add a b
def scale (g : Bool) (n d : Nat) (a : Ex) : Ex :=
  sel (Nat.beq d 1) (sel (Nat.beq n 1) (sel g (.smul true 1 a) a) (.smul g n a)) (.mul (.const g n d) a)
def times : Ex → Ex → Ex
  | .const g n d, b => match b with
    | .const g' n' d' => force (Nat.mul n n') fun n => force (Nat.mul d d') fun d => lowest (flip g g') n d
    | b => scale g n d b
  | a, b => match b with
    | .const g' n' d' => scale g' n' d' a
    | b => .mul a b
def isZero : Ex → Bool
  | .const _ n _ => Nat.beq n 0
  | _ => false
def plain : Ex → Bool
  | .const _ _ _ => true
  | .ref _ => true
  | _ => false
end Ex
abbrev Poly := List (List Nat × Ex)
def order : List Nat → List Nat → Nat
  | [], m => match m with | [] => 1 | _ :: _ => 0
  | a :: l, m => match m with
    | [] => 2
    | b :: m => sel (Nat.beq a b) (order l m) (sel (Nat.blt a b) 0 2)
namespace Poly
def cons (m : List Nat) (T : Ex) (p : Poly) : Poly := sel T.isZero p ((m, T) :: p)
def addTo (m : List Nat) (T : Ex) (p : Poly) (f : Poly → Poly) : Poly → Poly
  | [] => (m, T) :: p
  | (m', T') :: q => match order m m' with
    | 0 => (m, T) :: f ((m', T') :: q)
    | 1 => cons m (T.plus T') (f q)
    | _ => (m', T') :: addTo m T p f q
def add : Poly → Poly → Poly
  | [] => fun q => q
  | (m, T) :: p => addTo m T p (add p)
def put (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => sel (Nat.blt a b) (b :: put a l) (a :: b :: l)
def join : List Nat → List Nat → List Nat
  | [], m => m
  | a :: l, m => put a (join l m)
def shift (m : List Nat) (T : Ex) : Poly → Poly
  | [] => []
  | (m', T') :: q => cons (join m m') (T.times T') (shift m T q)
def mul : Poly → Poly → Poly
  | [], _ => []
  | (m, T) :: p, q => add (shift m T q) (mul p q)
end Poly
inductive Rule (κ : Type) : Type
  | key (k : κ)
  | num (g : Bool) (n d : Nat)
  | add (a b : Rule κ)
  | mul (a b : Rule κ)
  | inv (a : Rule κ)
structure Names (κ : Type) where
  code : κ → Nat
  same : κ → κ → Bool
  spec : ∀ k l, same k l = true → k = l
inductive Dict (κ : Type) : Type
  | leaf (l : List (κ × Poly))
  | node (a b : Dict κ)
namespace Dict
variable {κ : Type} (N : Names κ)
def empty : Nat → Dict κ
  | 0 => .leaf []
  | n + 1 => .node (empty n) (empty n)
def look (k : κ) : List (κ × Poly) → Option Poly
  | [] => none
  | c :: l => sel (N.same c.1 k) (some c.2) (look k l)
def find (k : κ) : Dict κ → Nat → Option Poly
  | .leaf l, _ => look N k l
  | .node a b, h => force (Nat.div h 2) fun h' => sel (Nat.beq (Nat.mod h 2) 0) (find k a h') (find k b h')
def get (D : Dict κ) (k : κ) : Option Poly := force (N.code k) (D.find N k)
def insert (c : κ × Poly) : Dict κ → Nat → Dict κ
  | .leaf l, _ => .leaf (c :: l)
  | .node a b, h => force (Nat.div h 2) fun h' =>
    sel (Nat.beq (Nat.mod h 2) 0) (.node (insert c a h') b) (.node a (insert c b h'))
def add (D : Dict κ) (k : κ) (p : Poly) : Dict κ := force (N.code k) (D.insert (k, p))
end Dict
section
variable {κ : Type} (N : Names κ) (rule : κ → Rule κ)
def Rule.poly (D : Dict κ) : Rule κ → Option Poly
  | .key k => D.get N k
  | .num g n d => some (Poly.cons [] (.const g n d) [])
  | .add a b => match a.poly D with
    | none => none
    | some p => match b.poly D with
      | none => none
      | some q => some (p.add q)
  | .mul a b => match a.poly D with
    | none => none
    | some p => match b.poly D with
      | none => none
      | some q => some (p.mul q)
  | .inv a => match a.poly D with
    | some [([], T)] => some [([], .inv T)]
    | _ => none
abbrev Lines := List (Path × Ex)
def hole : Ex := .ref .e
def Path.vacant {α : Type} : Path → Env α → Bool
  | .e, E => match E with | .nil => true | _ => false
  | .w p, E => match E with | .nil => true | .leaf _ => false | .node a _ _ _ => p.vacant a
  | .x p, E => match E with | .nil => true | .leaf _ => false | .node _ a _ _ => p.vacant a
  | .y p, E => match E with | .nil => true | .leaf _ => false | .node _ _ a _ => p.vacant a
  | .z p, E => match E with | .nil => true | .leaf _ => false | .node _ _ _ a => p.vacant a
def Path.used {α : Type} : Path → Env α → Bool
  | .e, E => match E with | .leaf _ => true | _ => false
  | .w p, E => match E with | .node a _ _ _ => p.used a | _ => false
  | .x p, E => match E with | .node _ a _ _ => p.used a | _ => false
  | .y p, E => match E with | .node _ _ a _ => p.used a | _ => false
  | .z p, E => match E with | .node _ _ _ a => p.used a | _ => false
def Ex.reads {α : Type} (E : Env α) : Ex → Bool
  | .ref p => p.used E
  | .const _ _ _ => true
  | .add a b => a.reads E && b.reads E
  | .smul _ _ a => a.reads E
  | .mul a b => a.reads E && b.reads E
  | .inv a => a.reads E
def book {α : Type} (k : Env Ex → Option α) : Lines → Env Ex → Option α
  | [], B => k B
  | (p, T) :: L, B => sel (T.reads B && p.vacant B) (book k L (B.set p T)) none
def seats {α : Type} (k : Env Ex → Option α) : List Path → Env Ex → Option α
  | [], B => k B
  | p :: l, B => sel (p.vacant B) (seats k l (B.set p hole)) none
section
variable (B : Env Ex)
def settle {α : Type} (k : Poly → List Path → Option α) : Poly → List Path → (Poly → Poly) → Option α
  | [], Q, f => k (f []) Q
  | (m, T) :: p, Q, f => sel T.plain (settle k p Q fun r => f ((m, T) :: r)) (match Q with
    | [] => none
    | q :: Q => sel (T.beq (B.get hole q)) (settle k p Q fun r => f ((m, .ref q) :: r)) none)
def tabulate {α : Type} (k : Dict κ → List Path → Option α) : List κ → Dict κ → List Path → Option α
  | [], D, Q => k D Q
  | a :: l, D, Q => match (rule a).poly N D with
    | none => none
    | some p => settle B (fun p Q => tabulate k l (D.add N a p) Q) p Q id
abbrev Places := List (List Nat × Path)
def place {α : Type} (k : Places → List Path → Option α) : Poly → List Path → (Places → Places) → Option α
  | [], Q, f => k (f []) Q
  | (m, T) :: p, Q, f => match T with
    | .ref q => place k p Q fun r => f ((m, q) :: r)
    | T => match Q with
      | [] => none
      | q :: Q => sel (T.beq (B.get hole q)) (place k p Q fun r => f ((m, q) :: r)) none
def layout {α : Type} (D : Dict κ) (k : List Places → Option α) :
    List (Rule κ) → List Path → (List Places → List Places) → Option α
  | [], _, f => k (f [])
  | a :: l, Q, f => match a.poly N D with
    | none => none
    | some p => place B (fun r Q => layout D k l Q fun rs => f (r :: rs)) p Q id
end
end
def Shape.plant {α β : Type} (s : Shape) : List α → (Env α → List α → β) → β :=
  Shape.rec (motive := fun _ => List α → (Env α → List α → β) → β) (fun l k => k .nil l)
    (fun l k => List.rec (motive := fun _ => β) (k .nil []) (fun t l _ => k (.leaf t) l) l)
    (fun _ _ _ _ f g h i l k => f l fun w l => g l fun x l => h l fun y l => i l fun z l =>
      k (.node w x y z) l) s
def pick (m : List Nat) (c z : Path) (E : Env Places) : Option (Env Places) :=
  match E.get [] z with
  | [] => none
  | (m', c') :: l => match order m m' with
    | 1 => sel (c.beq c') (some (E.set z l)) none
    | _ => none
def pickAll {α : Type} (m : List Nat) (c : Path) (k : Env Places → Option α) :
    List Path → Env Places → Option α
  | [], E => k E
  | z :: l, E => match pick m c z E with
    | none => none
    | some E => pickAll m c k l E
def pickTerms {α : Type} (m : List Nat) (k : Env Places → Option α) :
    List (Path × List Path) → Env Places → Option α
  | [], E => k E
  | (c, zs) :: l, E => pickAll m c (pickTerms m k l) zs E
def pickMons {α : Type} (k : Env Places → Option α) :
    List (List Nat) → List (List (Path × List Path)) → Env Places → Option α
  | [], l, E => match l with | [] => k E | _ :: _ => none
  | m :: ms, l, E => match l with
    | [] => none
    | t :: l => pickTerms m (pickMons k ms l) t E
def Env.bare : Env Places → Bool
  | .nil => true
  | .leaf l => match l with | [] => true | _ :: _ => false
  | .node w x y z => w.bare && (x.bare && (y.bare && z.bare))
structure Table (κ : Type) where
  atoms : List κ
  given : List κ
  rows : List κ
  entries : List (Rule κ)
  names : List (List Nat)
  places : List Path
namespace Table
variable {κ : Type} (N : Names κ) (rule : κ → Rule κ) (T : Table κ) (S : Sys)
def start : Dict κ :=
  (T.given.zip S.ins).foldl (fun D c => D.add N c.1 [([], .ref c.2)])
    (T.atoms.zipIdx.foldl (fun D c => D.add N c.1 [([c.2], .const false 1 1)]) (.empty 10))
def finish (rs : List Places) : Option Unit :=
  sel (Nat.beq S.shape.paths.length rs.length) (S.shape.plant rs fun E _ =>
    pickTerms [] (pickMons (fun E => sel E.bare (some ()) none) T.names (S.mons.map (·.terms))) S.one E) none
def check : Bool := (seats (book (fun B => tabulate N rule B (fun D Q =>
  layout N B D (T.finish S) T.entries Q id) T.rows (T.start N S) T.places) S.prog) S.ins .nil).isSome
end Table
end Checker
end
end

-- Checker.Mass
section
open Finset
noncomputable section
namespace Checker
def mass (m r : ℕ) : ℝ := ∏ i ∈ range m, (m - i * (1 / r : ℝ)) / (m + 1 - (i + 1) * (1 / r : ℝ))
theorem mass_eq (m n : ℕ) : mass m (n + 1) =
    ∏ i ∈ range n, ((m * n + (i + 1) : ℕ) : ℝ) / (m * (n + 1) + (i + 1) : ℕ) := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h₁ : ∀ a b : ℕ, (∏ i ∈ range b, ((a + (i + 1) : ℕ) : ℝ)) * a.factorial = (a + b).factorial := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [prod_range_succ, mul_right_comm, ih, ← Nat.cast_mul, mul_comm,
        show a + (b + 1) = a + b + 1 from rfl, ← Nat.factorial_succ]
  have h₂ : mass m (n + 1) = ∏ i ∈ range m, ((m * n + (i + 1) : ℕ) : ℝ) / (m * n + n + (i + 1) : ℕ) := by
    rw [mass, prod_div_distrib, prod_div_distrib]
    have e₁ : ∀ i ∈ range m, ((m : ℝ) - i * (1 / (n + 1 : ℕ) : ℝ)) =
        ((m * n + (m - 1 - i + 1) : ℕ) : ℝ) / (n + 1 : ℕ) := fun i hi => by
      have hi := mem_range.1 hi
      rw [show m * n + (m - 1 - i + 1) = m * (n + 1) - i by
        rw [Nat.mul_succ]; omega, Nat.cast_sub (by nlinarith)]
      push_cast; field_simp
    have e₂ : ∀ i ∈ range m, ((m : ℝ) + 1 - (i + 1) * (1 / (n + 1 : ℕ) : ℝ)) =
        ((m * n + n + (m - 1 - i + 1) : ℕ) : ℝ) / (n + 1 : ℕ) := fun i hi => by
      have hi := mem_range.1 hi
      rw [show m * n + n + (m - 1 - i + 1) = (m + 1) * (n + 1) - (i + 1) by
        rw [Nat.mul_succ, Nat.succ_mul]; omega, Nat.cast_sub (by nlinarith)]
      push_cast; field_simp
    rw [prod_congr rfl e₁, prod_congr rfl e₂, prod_div_distrib, prod_div_distrib,
      prod_range_reflect (fun i => ((m * n + (i + 1) : ℕ) : ℝ)),
      prod_range_reflect (fun i => ((m * n + n + (i + 1) : ℕ) : ℝ))]
    rw [div_div_div_cancel_right₀ (by positivity)]
  have hf : ∀ a : ℕ, (a.factorial : ℝ) ≠ 0 := fun a => by positivity
  have h₃ : ∀ a b : ℕ, ∏ i ∈ range b, ((a + (i + 1) : ℕ) : ℝ) = (a + b).factorial / a.factorial :=
    fun a b => by rw [eq_div_iff (hf a), h₁]
  rw [h₂, prod_div_distrib, prod_div_distrib, h₃, h₃, h₃, h₃,
    show m * n + n + m = m * (n + 1) + n by ring, show m * n + m = m * (n + 1) by ring]
  have := hf (m * n); have := hf (m * (n + 1)); have := hf (m * (n + 1) + n); have := hf (m * n + n)
  field_simp
section
variable {m n : ℕ} {x y : ℝ}
theorem factor_eq (hm : 0 < m) (hx : x = 1 / m) (hy : y = 1 / (n + 1 : ℕ)) (i : ℕ) :
    ((m * n + (i + 1) : ℕ) : ℝ) / (m * (n + 1) + (i + 1) : ℕ) =
      (1 - y + (i + 1 : ℕ) * (x * y)) / (1 + (i + 1 : ℕ) * (x * y)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hx, hy]
  push_cast
  field_simp
  ring
theorem mass_eq' (hm : 0 < m) (hx : x = 1 / m) (hy : y = 1 / (n + 1 : ℕ)) : mass m (n + 1) =
    (∏ i ∈ range n, (1 - y + (i + 1 : ℕ) * (x * y))) * (∏ i ∈ range n, (1 + (i + 1 : ℕ) * (x * y)))⁻¹ := by
  rw [mass_eq, prod_congr rfl fun i _ => factor_eq hm hx hy i, prod_div_distrib, div_eq_mul_inv]
theorem mass_pos (m n : ℕ) : 0 < mass m (n + 1) := by
  rw [mass_eq]; exact prod_pos fun i _ => by positivity
def ratio (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => ratio x y i + (i + 1 : ℕ) * (x * y * y) *
      ((1 - y + (i + 1 : ℕ) * (x * y)) * (1 + (i + 1 : ℕ) * (x * y) - x))⁻¹ * (1 + x * ratio x y i)
theorem mass_ratio (hm : 0 < m) (hx : x = 1 / m) (hy : y = 1 / (n + 1 : ℕ)) :
    mass (m - 1) (n + 1) = mass m (n + 1) * (1 + x * ratio x y n) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, mass_eq, mass_eq]
  suffices h : ∀ k, ∏ i ∈ range k, ((m * n + (i + 1) : ℕ) : ℝ) / (m * (n + 1) + (i + 1) : ℕ) =
      (∏ i ∈ range k, (((m + 1) * n + (i + 1) : ℕ) : ℝ) / ((m + 1) * (n + 1) + (i + 1) : ℕ)) *
        (1 + x * ratio x y k) from h n
  intro k
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, ih]
    have h : ((m * n + (k + 1) : ℕ) : ℝ) / (m * (n + 1) + (k + 1) : ℕ) =
        (((m + 1) * n + (k + 1) : ℕ) : ℝ) / ((m + 1) * (n + 1) + (k + 1) : ℕ) *
          (1 + x * ((k + 1 : ℕ) * (x * y * y) *
            ((1 - y + (k + 1 : ℕ) * (x * y)) * (1 + (k + 1 : ℕ) * (x * y) - x))⁻¹)) := by
      have h₁ : 1 - y + (k + 1 : ℕ) * (x * y) = ((m + 1) * n + (k + 1)) / ((m + 1) * (n + 1)) := by
        rw [hx, hy]; push_cast; field_simp; ring
      have h₂ : 1 + (k + 1 : ℕ) * (x * y) - x = (m * (n + 1) + (k + 1)) / ((m + 1) * (n + 1)) := by
        rw [hx, hy]; push_cast; field_simp; ring
      rw [h₁, h₂, hx, hy]
      push_cast
      field_simp
      ring
    rw [h, ratio]; ring
end
def logT (J : ℕ) (z : ℝ) : ℝ := ∑ j ∈ range J, (-1) ^ j * z ^ (j + 1) / (j + 1)
def logR (J : ℕ) (z : ℝ) : ℝ := Real.log (1 + z) - logT J z
theorem hasDerivAt_logR (J : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (logR J) ((-z) ^ J / (1 + z)) z := by
  have h₁ : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + z)) z :=
    (((hasDerivAt_id z).const_add 1).log (by simp; positivity))
  have h₂ : HasDerivAt (logT J) (∑ j ∈ range J, (-z) ^ j) z := by
    have := HasDerivAt.fun_sum (u := range J) (A := fun j z => (-1 : ℝ) ^ j * z ^ (j + 1) / (j + 1))
      (A' := fun j => (-z) ^ j) (x := z) fun j _ => by
        have := (((hasDerivAt_pow (j + 1) z).const_mul ((-1 : ℝ) ^ j)).div_const ((j : ℝ) + 1))
        convert this using 1
        rw [Nat.add_sub_cancel, neg_pow]; push_cast; field_simp
    exact this
  convert h₁.sub h₂ using 1
  · rfl
  have h : (1 : ℝ) + z ≠ 0 := by positivity
  have := geom_sum_mul (-z) J
  rw [div_sub' h, div_left_inj₀ h]
  linarith
theorem logR_sub_le (J : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |logR J b - logR J a| ≤ b ^ J * (b - a) := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := logR J)
    (f' := fun z => (-z) ^ J / (1 + z)) (s := Set.Icc 0 b) (C := b ^ J) (x := a) (y := b)
    (fun z hz => (hasDerivAt_logR J hz.1).hasDerivWithinAt) (fun z hz => by
      rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg hz.1,
        Real.norm_of_nonneg (by linarith [hz.1] : (0 : ℝ) ≤ 1 + z)]
      calc _ ≤ z ^ J / 1 := by gcongr; exacts [pow_nonneg hz.1 _, by linarith [hz.1]]
        _ ≤ b ^ J := by rw [div_one]; exact pow_le_pow_left₀ hz.1 hz.2 J)
    (convex_Icc 0 b) ⟨ha, hab⟩ ⟨ha.trans hab, le_rfl⟩
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hab)] at this
theorem logR_sub_sub_le (J : ℕ) {c d s t : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) (hs : 0 < s)
    (hst : s ≤ t) : |(logR J (d * t) - logR J (c * t)) - (logR J (d * s) - logR J (c * s))| ≤
      (J + 1) * t ^ J * (d - c) * (t - s) := by
  have ht : 0 < t := hs.trans_le hst
  have hk : ∀ z : ℝ, 0 ≤ z → HasDerivAt (fun z : ℝ => (-1) ^ J * (z ^ (J + 1) / (1 + z)))
      ((-1) ^ J * ((((J + 1 : ℕ) : ℝ) * z ^ J * (1 + z) - z ^ (J + 1) * 1) / (1 + z) ^ 2)) z :=
    fun z hz => (((hasDerivAt_pow (J + 1) z).div ((hasDerivAt_id z).const_add 1)
      (by simp; positivity)).const_mul _)
  have hk' : ∀ z ∈ Set.Icc 0 (d * t),
      ‖(-1 : ℝ) ^ J * ((((J + 1 : ℕ) : ℝ) * z ^ J * (1 + z) - z ^ (J + 1) * 1) / (1 + z) ^ 2)‖ ≤
        (J + 1) * t ^ J := by
    intro z hz
    have hz0 := hz.1
    have hzt : z ≤ t := hz.2.trans (by nlinarith)
    have h₀ : (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * z ^ J * (1 + z) - z ^ (J + 1) * 1 := by
      push_cast; rw [pow_succ]
      have : (0 : ℝ) ≤ J * z ^ J * (1 + z) := by positivity
      nlinarith [pow_nonneg hz0 J]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (div_nonneg h₀ (by positivity)), div_le_iff₀ (by positivity)]
    have h₁ : z ^ J ≤ t ^ J := pow_le_pow_left₀ hz0 hzt J
    have h₂ : (0 : ℝ) ≤ z ^ (J + 1) := by positivity
    have h₃ : (0 : ℝ) ≤ t ^ J := by positivity
    calc _ ≤ ((J : ℝ) + 1) * z ^ J * (1 + z) := by push_cast; linarith
      _ ≤ ((J : ℝ) + 1) * t ^ J * (1 + z) := by gcongr
      _ ≤ _ := by
        have : (0 : ℝ) ≤ ((J : ℝ) + 1) * t ^ J := by positivity
        nlinarith [mul_nonneg this (mul_nonneg hz0 (by linarith : (0 : ℝ) ≤ 1 + z))]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => logR J (d * s) - logR J (c * s))
    (f' := fun s => (-(d * s)) ^ J / (1 + d * s) * d - (-(c * s)) ^ J / (1 + c * s) * c)
    (s := Set.Icc s t) (C := (J + 1) * t ^ J * (d - c)) (x := s) (y := t)
    (fun u hu => by
      have hu0 : 0 ≤ u := hs.le.trans hu.1
      have h : ∀ a : ℝ, 0 ≤ a → HasDerivAt (fun s => logR J (a * s))
          ((-(a * u)) ^ J / (1 + a * u) * a) u := fun a ha =>
        (hasDerivAt_logR J (mul_nonneg ha hu0)).comp u (by simpa using (hasDerivAt_id u).const_mul a)
      exact ((h d (hc.trans hcd)).sub (h c hc)).hasDerivWithinAt)
    (fun u hu => by
      have hu0 : 0 < u := hs.trans_le hu.1
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z : ℝ => (-1) ^ J * (z ^ (J + 1) / (1 + z))) (s := Set.Icc 0 (d * t))
        (x := c * u) (y := d * u) (fun z hz => (hk z hz.1).hasDerivWithinAt) hk' (convex_Icc _ _)
        ⟨by positivity, by
          exact (mul_le_mul_of_nonneg_right hcd hu0.le).trans
            (mul_le_mul_of_nonneg_left hu.2 (hc.trans hcd))⟩
        ⟨mul_nonneg (hc.trans hcd) hu0.le, mul_le_mul_of_nonneg_left hu.2 (hc.trans hcd)⟩
      have h₁ : ∀ a : ℝ, 0 ≤ a → (-(a * u)) ^ J / (1 + a * u) * a =
          (-1) ^ J * ((a * u) ^ (J + 1) / (1 + a * u)) / u := fun a ha => by
        rw [neg_pow, pow_succ (a * u)]; field_simp
      rw [h₁ d (hc.trans hcd), h₁ c hc, ← sub_div, norm_div, Real.norm_of_nonneg hu0.le,
        div_le_iff₀ hu0]
      refine h.trans (le_of_eq ?_)
      rw [← sub_mul, norm_mul, Real.norm_of_nonneg hu0.le, Real.norm_of_nonneg (sub_nonneg.2 hcd)]
      ring)
    (convex_Icc s t) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hst)] at this
end Checker
end
end

-- Checker.Series
section
open Finset
noncomputable section
namespace Checker
def avg (n : ℕ) (y : ℝ) (j : ℕ) : ℝ := y * ∑ i ∈ range (n + 1), (i * y) ^ j
def coef (n : ℕ) (y : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j / (j + 1) * (avg n y (j + 1) * (((1 - y)⁻¹ ^ (j + 1) - 1) / y))
section
variable {m n J : ℕ} {x y : ℝ}
theorem avg_zero (hy : y = 1 / (n + 1 : ℕ)) : avg n y 0 = 1 := by
  rw [avg, hy]; push_cast; simp; field_simp
theorem avg_sum (hy : y = 1 / (n + 1 : ℕ)) (N : ℕ) :
    ∑ h ∈ range (N + 1), ((N + 1).choose h : ℝ) * (y ^ (N - h) * avg n y h) = 1 := by
  have h₁ : ∀ i : ℕ, ∑ h ∈ range (N + 1), ((N + 1).choose h : ℝ) * (i : ℝ) ^ h =
      ((i + 1 : ℕ) : ℝ) ^ (N + 1) - (i : ℝ) ^ (N + 1) := fun i => by
    have := add_pow (i : ℝ) 1 (N + 1)
    rw [sum_range_succ] at this
    push_cast
    rw [this]
    simp [mul_comm]
  have h₂ : ∑ h ∈ range (N + 1), ((N + 1).choose h : ℝ) * (y ^ (N - h) * avg n y h) =
      y ^ (N + 1) * ∑ i ∈ range (n + 1), ∑ h ∈ range (N + 1), ((N + 1).choose h : ℝ) * (i : ℝ) ^ h := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun h hh => ?_
    have hN : N + 1 = (N - h) + 1 + h := by have := mem_range.1 hh; omega
    rw [avg, mul_sum, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [hN, pow_add, pow_add]
    rw [← hN, mul_pow]; ring
  rw [h₂, sum_congr rfl fun i _ => h₁ i, sum_range_sub (fun i : ℕ => (i : ℝ) ^ (N + 1)), hy]
  simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
theorem avg_succ (hy : y = 1 / (n + 1 : ℕ)) (j : ℕ) : avg n y (j + 1) = 1 / (j + 2 : ℕ) *
    (1 - ∑ h ∈ range (j + 1), ((j + 2).choose h : ℝ) * (y ^ (j + 1 - h) * avg n y h)) := by
  have := avg_sum hy (j + 1)
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_succ_self_right] at this
  rw [one_div, eq_inv_mul_iff_mul_eq₀ (by positivity)]
  linarith
theorem log_one_sub (hy : y = 1 / (n + 1 : ℕ)) (hn : 1 ≤ n) (J : ℕ) :
    |n * Real.log (1 - y) - (∑ j ∈ range J, 1 / ((j + 1) * (j + 2) : ℕ) * y ^ (j + 1) - 1)| ≤
      2 * y ^ (J + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyn : y * (n + 1) = 1 := by rw [hy]; push_cast; field_simp
  have hy1 : y < 1 := by nlinarith
  have h := Real.abs_log_sub_add_sum_range_le (x := y) (by rwa [abs_of_pos hy0]) (J + 1)
  rw [abs_of_pos hy0] at h
  have hs : ∀ J : ℕ, (n : ℝ) * ∑ i ∈ range (J + 1), y ^ (i + 1) / (i + 1) =
      1 - ∑ j ∈ range J, 1 / ((j + 1) * (j + 2) : ℕ) * y ^ (j + 1) - y ^ (J + 1) / (J + 1) := by
    intro J
    induction J with
    | zero => simp; linarith
    | succ J ih =>
      rw [sum_range_succ, mul_add, ih, sum_range_succ (fun j : ℕ => 1 / (((j + 1) * (j + 2) : ℕ) : ℝ) *
        y ^ (j + 1))]
      have : (n : ℝ) * y ^ (J + 1 + 1) = y ^ (J + 1) * (1 - y) := by rw [pow_succ]; linear_combination y ^ (J + 1) * hyn
      rw [mul_div_assoc', this]
      push_cast
      rw [pow_succ y (J + 1)]
      field_simp
      ring
  have h₁ : (n : ℝ) * Real.log (1 - y) -
      (∑ j ∈ range J, 1 / ((j + 1) * (j + 2) : ℕ) * y ^ (j + 1) - 1) =
      n * (∑ i ∈ range (J + 1), y ^ (i + 1) / (i + 1) + Real.log (1 - y)) + y ^ (J + 1) / (J + 1) := by
    rw [mul_add, hs]; ring
  have h₂ : (n : ℝ) * (y ^ (J + 1 + 1) / (1 - y)) = y ^ (J + 1) := by
    have : 1 - y = n * y := by linarith
    rw [this, pow_succ]; field_simp
  have h₃ : y ^ (J + 1) / (J + 1) ≤ y ^ (J + 1) :=
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) J])
  rw [h₁]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n),
    abs_of_nonneg (by positivity : 0 ≤ y ^ (J + 1) / (J + 1))]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ n)
  linarith
def low (y : ℝ) (i : ℕ) : ℝ := (i + 1 : ℕ) * y
def high (y : ℝ) (i : ℕ) : ℝ := (i + 1 : ℕ) * y * (1 - y)⁻¹
def errX (J n : ℕ) (x y : ℝ) : ℝ := ∑ i ∈ range n, (logR J (high y i * x) - logR J (low y i * x))
theorem high_bounds (hy : y = 1 / (n + 1 : ℕ)) (hn : 1 ≤ n) {i : ℕ} (hi : i ∈ range n) :
    0 < low y i ∧ low y i ≤ high y i ∧ high y i ≤ 1 ∧ high y i - low y i ≤ y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyn : y * (n + 1) = 1 := by rw [hy]; push_cast; field_simp
  have h1 : 1 - y = n * y := by linarith
  have h1' : 0 < 1 - y := by rw [h1]; positivity
  have hl : 0 < low y i := by rw [low]; positivity
  have hi' : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast mem_range.1 hi
  have hh : high y i ≤ 1 := by
    rw [high, ← div_eq_mul_inv, div_le_one h1', h1]; gcongr
  have he : low y i = high y i * (1 - y) := by rw [high, low]; field_simp
  have h0 : 0 < high y i := by rw [high]; positivity
  exact ⟨hl, by rw [he]; nlinarith, hh, by rw [he]; nlinarith⟩
theorem errX_le (hy : y = 1 / (n + 1 : ℕ)) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    |errX J n x y| ≤ x ^ (J + 1) := by
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyn : y * (n + 1) = 1 := by rw [hy]; push_cast; field_simp
  calc _ ≤ ∑ i ∈ range n, x ^ J * (y * x) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        obtain ⟨h₁, h₂, h₃, h₄⟩ := high_bounds hy hn hi
        refine (logR_sub_le J (by positivity) (mul_le_mul_of_nonneg_right h₂ hx)).trans ?_
        have h₅ : high y i * x ≤ x := by nlinarith
        have h₆ : 0 ≤ high y i * x := mul_nonneg (h₁.le.trans h₂) hx
        have h₇ : high y i * x - low y i * x ≤ y * x := by nlinarith
        have h₈ : 0 ≤ high y i * x - low y i * x := by nlinarith
        gcongr
    _ = (n * y) * x ^ (J + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 1 * x ^ (J + 1) := by gcongr; linarith
    _ = _ := one_mul _
theorem errX_sub_le (hy : y = 1 / (n + 1 : ℕ)) (hn : 1 ≤ n) (hx : 0 < x) {u : ℝ} (hu : x ≤ u) :
    |errX J n u y - errX J n x y| ≤ (J + 1) * u ^ J * (u - x) := by
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyn : y * (n + 1) = 1 := by rw [hy]; push_cast; field_simp
  have hu0 : 0 < u := hx.trans_le hu
  rw [errX, errX, ← sum_sub_distrib]
  calc _ ≤ ∑ i ∈ range n, (J + 1) * u ^ J * y * (u - x) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        obtain ⟨h₁, h₂, h₃, h₄⟩ := high_bounds hy hn hi
        refine (logR_sub_sub_le J h₁.le h₂ h₃ hx hu).trans ?_
        have : 0 ≤ u - x := by linarith
        gcongr
    _ = (n * y) * ((J + 1) * u ^ J * (u - x)) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 1 * ((J + 1) * u ^ J * (u - x)) := by
        have : 0 ≤ u - x := by linarith
        gcongr; linarith
    _ = _ := one_mul _
theorem sum_logT (hy : y = 1 / (n + 1 : ℕ)) (J : ℕ) (x : ℝ) :
    ∑ i ∈ range n, (logT J (high y i * x) - logT J (low y i * x)) =
      ∑ j ∈ range J, coef n y j * x ^ (j + 1) := by
  have hy0 : y ≠ 0 := by rw [hy]; positivity
  simp only [logT, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [coef, avg, sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, add_zero]
  rw [mul_sum, sum_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [high, low, mul_pow, mul_pow (_ * _) (1 - y)⁻¹, mul_pow _ x]
  field_simp
theorem log_mass (hm : 0 < m) (hn : 1 ≤ n) (hx : x = 1 / m) (hy : y = 1 / (n + 1 : ℕ)) (J : ℕ) :
    Real.log (mass m (n + 1)) = n * Real.log (1 - y) + ∑ j ∈ range J, coef n y j * x ^ (j + 1) +
      errX J n x y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyn : y * (n + 1) = 1 := by rw [hy]; push_cast; field_simp
  have h1 : 1 - y = n * y := by linarith
  have h1' : 0 < 1 - y := by rw [h1]; positivity
  have hx0 : 0 < x := by rw [hx]; positivity
  rw [mass_eq, prod_congr rfl fun i _ => factor_eq hm hx hy i, Real.log_prod]
  · rw [← sum_logT hy, add_assoc, errX, ← sum_add_distrib]
    have h : ∀ i ∈ range n, Real.log ((1 - y + (i + 1 : ℕ) * (x * y)) / (1 + (i + 1 : ℕ) * (x * y))) =
        Real.log (1 - y) + (logT J (high y i * x) - logT J (low y i * x) +
          (logR J (high y i * x) - logR J (low y i * x))) := fun i _ => by
      have e₁ : 1 - y + (i + 1 : ℕ) * (x * y) = (1 - y) * (1 + high y i * x) := by
        rw [high]; field_simp
      have e₂ : 1 + (i + 1 : ℕ) * (x * y) = 1 + low y i * x := by rw [low]; ring
      have p₁ : 0 < 1 + high y i * x := by rw [high]; positivity
      have p₂ : 0 < 1 + low y i * x := by rw [low]; positivity
      rw [e₁, e₂, Real.log_div (by positivity) p₂.ne', Real.log_mul h1'.ne' p₁.ne', logR, logR]
      ring
    rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  · intro i _; positivity
theorem log_mass_bounds (hm : 0 < m) (hn : 1 ≤ n) :
    -1 ≤ Real.log (mass m (n + 1)) ∧ Real.log (mass m (n + 1)) ≤ 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y : ℝ := 1 / (n + 1 : ℕ) with hy
  set x : ℝ := 1 / m with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hyn : y * (n + 1) = 1 := by rw [hy]; push_cast; field_simp
  have hy0 : 0 < y := by rw [hy]; positivity
  have h1 : 1 - y = n * y := by linarith
  have h1' : 0 < 1 - y := by rw [h1]; positivity
  constructor
  · have h := log_mass hm hn hx hy 0
    rw [range_zero, sum_empty, add_zero] at h
    have h₂ : 0 ≤ errX 0 n x y := sum_nonneg fun i hi => by
      obtain ⟨h₁, h₂, -, -⟩ := high_bounds hy hn hi
      simp only [logR, logT, range_zero, sum_empty, sub_zero]
      exact sub_nonneg.2 (Real.log_le_log (by positivity) (by nlinarith))
    have h₃ := Real.one_sub_inv_le_log_of_pos h1'
    have h₄ : (n : ℝ) * (1 - (1 - y)⁻¹) = -1 := by rw [h1]; field_simp; linarith
    have := mul_le_mul_of_nonneg_left h₃ (by positivity : (0 : ℝ) ≤ n)
    linarith
  · refine Real.log_nonpos (mass_pos m n).le ?_
    rw [mass_eq]
    refine (prod_induction _ (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩) ⟨zero_le_one, le_rfl⟩
      fun i _ => ⟨by positivity, ?_⟩).2
    rw [div_le_one (by positivity)]
    exact_mod_cast (by nlinarith : m * n + (i + 1) ≤ m * (n + 1) + (i + 1))
end
end Checker
end
end

