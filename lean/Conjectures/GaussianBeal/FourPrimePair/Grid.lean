import Conjectures.GaussianBeal.QuinticSevenInner.Base

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, Conjectures.GaussianBeal.QuinticSevenInner.Base
by xli1110 (46a68176de). The grid now covers each coordinate in [-163,163].
We use a row stride of 600 with an 88-bit left margin for the residue tests.
-/
namespace Gaussian47

open QSI (combL comb_spec)

structure Gate where
  p : Nat
  e : Nat
  s : Nat
  kd : Nat
  T : Nat

def rj (p e s j : Nat) : Nat := (88 + p - (e * j + s) % p) % p

def blockF (p e s : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => blockF p e s j + (1 <<< (j * 600 + rj p e s j))

def rowsD (p B : Nat) : Nat → Nat
  | 0 => B
  | k + 1 => rowsD p B k + (rowsD p B k <<< (p * 2 ^ k * 600))

def G0 (g : Gate) : Nat :=
  (rowsD g.p (blockF g.p g.e g.s g.p) g.kd &&& (2 ^ (327 * 600) - 1)) * combL g.p g.T

def growV : Nat → Nat → Nat → Nat
  | F, _, 0 => F
  | F, R, n + 1 => growV (F ||| (F <<< (R * 600))) (2 * R) n

def valid : Nat := growV ((2 ^ 327 - 1) <<< 88) 1 9

def GateOK (g : Gate) : Bool :=
  decide (0 < g.p) && (g.e * g.e + 1) % g.p == 0 && g.s == g.p - ((1 + g.e) * 163) % g.p &&
    decide (327 ≤ g.p * 2 ^ g.kd) && decide (88 + 327 ≤ g.T * g.p) &&
    decide (g.T * g.p + g.p ≤ 601) && decide (g.p ≤ 89)

/-! ### Row blocks -/

def RowsProp (p e s R J X : Nat) : Prop :=
  (∀ j w, j < J → w < 601 - p →
      (R * X).testBit (j * 600 + rj p e s j + w) = X.testBit w) ∧
    R * X < 2 ^ (J * 600)

theorem rj_lt {p e s j : Nat} (hp : 0 < p) : rj p e s j < p := Nat.mod_lt _ hp

theorem rj_period (p e s j k : Nat) : rj p e s (j + p * k) = rj p e s j := by
  unfold rj
  have : (e * (j + p * k) + s) % p = (e * j + s) % p := by
    have h : e * (j + p * k) + s = e * j + s + p * (e * k) := by ring
    rw [h, Nat.add_mul_mod_self_left]
  rw [this]

theorem block_spec {p e s X : Nat} (hp : 0 < p) (hpP : p ≤ 89) (hX : X < 2 ^ (601 - p)) :
    ∀ J, RowsProp p e s (blockF p e s J) J X := by
  intro J
  induction J with
  | zero => simp [RowsProp, blockF]
  | succ J ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hrlJ := rj_lt (e := e) (s := s) (j := J) hp
    have hA : blockF p e s J * X < 2 ^ (J * 600 + rj p e s J) :=
      lt_of_lt_of_le ih2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hrw : blockF p e s (J + 1) * X =
        2 ^ (J * 600 + rj p e s J) * X + blockF p e s J * X := by
      simp only [blockF, Nat.shiftLeft_eq, Nat.one_mul]; ring
    refine ⟨?_, ?_⟩
    · intro j w hj hw
      rw [hrw, Nat.testBit_two_pow_mul_add _ hA]
      by_cases hjJ : j < J
      · have hrl := rj_lt (e := e) (s := s) (j := j) hp
        have hlt : j * 600 + rj p e s j + w < J * 600 + rj p e s J := by omega
        simp only [hlt, ite_true]
        exact ih1 j w hjJ hw
      · have hjeq : j = J := by omega
        subst hjeq
        have hge : ¬ (j * 600 + rj p e s j + w < j * 600 + rj p e s j) := by omega
        simp only [hge, ite_false]
        congr 1
        omega
    · rw [hrw]
      have hX' : X + 1 ≤ 2 ^ (601 - p) := hX
      have h1 : 2 ^ (J * 600 + rj p e s J) * X + 2 ^ (J * 600 + rj p e s J) ≤
          2 ^ ((J + 1) * 600) := by
        calc 2 ^ (J * 600 + rj p e s J) * X + 2 ^ (J * 600 + rj p e s J) =
              2 ^ (J * 600 + rj p e s J) * (X + 1) := by ring
          _ ≤ 2 ^ (J * 600 + rj p e s J) * 2 ^ (601 - p) := Nat.mul_le_mul_left _ hX'
          _ = 2 ^ (J * 600 + rj p e s J + (601 - p)) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ ((J + 1) * 600) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem rows_spec {p e s X : Nat} (hp : 0 < p) (hpP : p ≤ 89) (hX : X < 2 ^ (601 - p)) :
    ∀ k, RowsProp p e s (rowsD p (blockF p e s p) k) (p * 2 ^ k) X := by
  intro k
  induction k with
  | zero => simpa [rowsD] using block_spec (e := e) (s := s) hp hpP hX p
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hA : rowsD p (blockF p e s p) k * X < 2 ^ (p * 2 ^ k * 600) := ih2
    have hrw : rowsD p (blockF p e s p) (k + 1) * X =
        2 ^ (p * 2 ^ k * 600) * (rowsD p (blockF p e s p) k * X) +
          rowsD p (blockF p e s p) k * X := by
      simp only [rowsD, Nat.shiftLeft_eq]; ring
    have h2k : p * 2 ^ (k + 1) = p * 2 ^ k + p * 2 ^ k := by ring
    refine ⟨?_, ?_⟩
    · intro j w hj hw
      rw [hrw, Nat.testBit_two_pow_mul_add _ hA]
      have hrl := rj_lt (e := e) (s := s) (j := j) hp
      by_cases hjk : j < p * 2 ^ k
      · have hlt : j * 600 + rj p e s j + w < p * 2 ^ k * 600 := by omega
        simp only [hlt, ite_true]
        exact ih1 j w hjk hw
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + p * 2 ^ k := ⟨j - p * 2 ^ k, by omega⟩
        have hper := rj_period p e s j' (2 ^ k)
        have hj' : j' < p * 2 ^ k := by omega
        have heq : (j' + p * 2 ^ k) * 600 + rj p e s (j' + p * 2 ^ k) + w =
            p * 2 ^ k * 600 + (j' * 600 + rj p e s j' + w) := by
          rw [hper]; ring
        rw [heq]
        have hge : ¬ (p * 2 ^ k * 600 + (j' * 600 + rj p e s j' + w) < p * 2 ^ k * 600) := by
          omega
        simp only [hge, ite_false, Nat.add_sub_cancel_left]
        exact ih1 j' w hj' hw
    · rw [hrw]
      have h2e : p * 2 ^ (k + 1) * 600 = p * 2 ^ k * 600 + p * 2 ^ k * 600 := by ring
      have h2 : 2 ^ (p * 2 ^ (k + 1) * 600) = 2 ^ (p * 2 ^ k * 600) * 2 ^ (p * 2 ^ k * 600) := by
        rw [h2e, Nat.pow_add]
      rw [h2]
      have hA' : rowsD p (blockF p e s p) k * X + 1 ≤ 2 ^ (p * 2 ^ k * 600) := hA
      calc 2 ^ (p * 2 ^ k * 600) * (rowsD p (blockF p e s p) k * X) +
            rowsD p (blockF p e s p) k * X <
            2 ^ (p * 2 ^ k * 600) * (rowsD p (blockF p e s p) k * X) +
              2 ^ (p * 2 ^ k * 600) := Nat.add_lt_add_left hA _
        _ = 2 ^ (p * 2 ^ k * 600) * (rowsD p (blockF p e s p) k * X + 1) := by ring
        _ ≤ 2 ^ (p * 2 ^ k * 600) * 2 ^ (p * 2 ^ k * 600) := Nat.mul_le_mul_left _ hA'

/-! ### Phase arithmetic -/

theorem phase_mod {p e s i j : Nat} (hp : 0 < p) (hpO : p ≤ 89) :
    (88 + i - rj p e s j) % p = (i + e * j + s) % p := by
  unfold rj
  have hup : (e * j + s) % p < p := Nat.mod_lt _ hp
  have key : (i + e * j + s) % p = (i + (e * j + s) % p) % p := by
    rw [Nat.add_assoc, Nat.add_mod_mod]
  rw [key]
  generalize (e * j + s) % p = u at hup ⊢
  have hqp : p ≤ 88 + p - u := by omega
  have hd : 0 < (88 + p - u) / p := Nat.div_pos hqp hp
  have hdecomp := Nat.mod_add_div (88 + p - u) p
  obtain ⟨d', hd'⟩ : ∃ d', (88 + p - u) / p = d' + 1 := ⟨(88 + p - u) / p - 1, by omega⟩
  rw [hd', Nat.mul_add, Nat.mul_one] at hdecomp
  have hrl : (88 + p - u) % p < p := Nat.mod_lt _ hp
  generalize (88 + p - u) % p = r at hdecomp hrl ⊢
  have hw : 88 + i - r = (i + u) + p * d' := by
    have h := hdecomp
    generalize p * d' = D at h ⊢
    omega
  rw [hw, Nat.add_mul_mod_self_left]

/-! ### One gate -/

theorem gate_bit {g : Gate} (hg : GateOK g = true) {n i j : Nat} (hn : n < 2 ^ g.p)
    (hi : i < 327) (hj : j < 327) :
    (G0 g * n).testBit (j * 600 + 88 + i) = n.testBit ((i + g.e * j + g.s) % g.p) := by
  simp only [GateOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hp, he⟩, hs⟩, hkd⟩, hT1⟩, hT2⟩, hp341⟩ := hg
  have hc := comb_spec g.p g.T n hn
  have hX : combL g.p g.T * n < 2 ^ (601 - g.p) :=
    lt_of_lt_of_le hc.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR := rows_spec (e := g.e) (s := g.s) hp hp341 hX g.kd
  set R := rowsD g.p (blockF g.p g.e g.s g.p) g.kd with hRdef
  set X := combL g.p g.T * n with hXdef
  have hz : j * 600 + 88 + i < 327 * 600 := by omega
  have hG : G0 g * n = (R % 2 ^ (327 * 600)) * X := by
    simp only [G0, Nat.and_two_pow_sub_one_eq_mod, hRdef, hXdef]; ring
  have hmod : ((R % 2 ^ (327 * 600)) * X) % 2 ^ (327 * 600) = (R * X) % 2 ^ (327 * 600) :=
    Nat.mod_mul_mod _ _ _
  have hbit : (G0 g * n).testBit (j * 600 + 88 + i) = (R * X).testBit (j * 600 + 88 + i) := by
    rw [hG]
    have e1 := Nat.testBit_mod_two_pow ((R % 2 ^ (327 * 600)) * X) (327 * 600)
      (j * 600 + 88 + i)
    have e2 := Nat.testBit_mod_two_pow (R * X) (327 * 600) (j * 600 + 88 + i)
    rw [hmod] at e1
    simp only [hz, decide_true, Bool.true_and] at e1 e2
    rw [← e1, e2]
  rw [hbit]
  have hrl := rj_lt (e := g.e) (s := g.s) (j := j) hp
  have hpos : j * 600 + 88 + i = j * 600 + rj g.p g.e g.s j + (88 + i - rj g.p g.e g.s j) := by
    omega
  rw [hpos, hR.1 j _ (by omega) (by omega), hc.1 _ (by omega), phase_mod hp hp341]

/-! ### Valid mask -/

theorem growV_spec : ∀ n F R, (∀ j i, j < R → i < 327 → F.testBit (j * 600 + 88 + i) = true) →
    ∀ j i, j < R * 2 ^ n → i < 327 → (growV F R n).testBit (j * 600 + 88 + i) = true := by
  intro n
  induction n with
  | zero => intro F R h j i hj hi; simp only [growV]; exact h j i (by simpa using hj) hi
  | succ n ih =>
    intro F R h j i hj hi
    simp only [growV]
    apply ih _ (2 * R) _ j i (by rw [Nat.pow_succ] at hj; linarith) hi
    intro j' i' hj' hi'
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hjR : j' < R
    · left; exact h j' i' hjR hi'
    · right
      rw [Nat.testBit_shiftLeft]
      obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + R := ⟨j' - R, by omega⟩
      have h1 : (j'' + R) * 600 + 88 + i' ≥ R * 600 := by nlinarith
      have h2 : (j'' + R) * 600 + 88 + i' - R * 600 = j'' * 600 + 88 + i' := by
        rw [Nat.add_mul]; omega
      simp only [h1, decide_true, Bool.true_and, h2]
      exact h j'' i' (by omega) hi'

theorem valid_bit {i j : Nat} (hi : i < 327) (hj : j < 327) :
    valid.testBit (j * 600 + 88 + i) = true := by
  unfold valid
  apply growV_spec 9 _ 1 _ j i (by norm_num; omega) hi
  intro j' i' hj' hi'
  have : j' = 0 := by omega
  subst this
  rw [Nat.testBit_shiftLeft]
  simp only [Nat.zero_mul, Nat.zero_add, ge_iff_le, Nat.le_add_right, decide_true,
    Bool.true_and, Nat.add_sub_cancel_left, Nat.testBit_two_pow_sub_one, hi', decide_true]

/-! ### Soundness of one gate for an actual solution -/

theorem b_box {b : GaussianInt} (hb : b.norm.natAbs ≤ 26880) :
    -163 ≤ b.re ∧ b.re ≤ 163 ∧ -163 ≤ b.im ∧ b.im ≤ 163 := by
  have hn : b.norm = b.re * b.re + b.im * b.im := by
    rw [Zsqrtd.norm_def]; ring
  have h0 : 0 ≤ b.norm := by rw [hn]; nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  have h1 : b.norm ≤ 26880 := by
    have h2 := Int.natAbs_of_nonneg h0
    rw [← h2]; exact_mod_cast hb
  rw [hn] at h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg b.re, sq_nonneg b.im]

end Gaussian47
