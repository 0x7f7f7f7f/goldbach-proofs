import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Base
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Join

open Finset

namespace P61.Base

variable (B : Base)

def Valid (i : ℕ × ℤ) : Prop := i.2 ≠ 0 ∧ ¬ (B.b : ℤ) ∣ i.2

noncomputable def lam (i : ℕ × ℤ) : ℝ := (-B.α) ^ i.1 * i.2

noncomputable def mu (i : ℕ × ℤ) : ℝ := B.q ^ i.1 * i.2

noncomputable def mass (i : ℕ × ℤ) : ℝ := |B.lam i|

noncomputable def slope (x y : ℝ) : ℝ := x * ((1 + B.q) / B.q) + y * (1 - B.α⁻¹)

noncomputable def theta (i : ℕ × ℤ) : ℝ := B.slope (B.lam i) (B.mu i)

def depth (k : ℤ) : ℕ :=
  Nat.findGreatest (fun j => (B.b : ℤ) ^ j ∣ k) k.natAbs

theorem depth_le (k : ℤ) : B.depth k ≤ k.natAbs := Nat.findGreatest_le _

def reduced (k : ℤ) : ℕ × ℤ := (B.depth k, k / (B.b : ℤ) ^ B.depth k)

theorem reduced_eq (k : ℤ) : (B.b : ℤ) ^ B.depth k * (B.reduced k).2 = k :=
  Int.mul_ediv_cancel' (Nat.findGreatest_spec (P := fun j => (B.b : ℤ) ^ j ∣ k)
    (Nat.zero_le k.natAbs) (by simp))

theorem reduced_valid {k : ℤ} (hk : k ≠ 0) : B.Valid (B.reduced k) := by
  constructor
  · intro h
    apply hk
    rw [← B.reduced_eq k, h, mul_zero]
  · rintro ⟨m, hm⟩
    have hd : (B.b : ℤ) ^ (B.depth k + 1) ∣ k := by
      refine ⟨m, ?_⟩
      rw [pow_succ, mul_assoc, ← hm, B.reduced_eq]
    have hn := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natAbs_dvd_natAbs.mpr hd)
    rw [Int.natAbs_pow, Int.natAbs_natCast] at hn
    exact Nat.findGreatest_is_greatest (P := fun j => (B.b : ℤ) ^ j ∣ k)
      (Nat.lt_succ_self (B.depth k)) ((Nat.lt_pow_self B.hb).trans_le hn).le hd

def freqSet (N : ℕ) : Finset (ℕ × ℤ) :=
  (((Icc (-(N : ℤ)) N).erase 0).image B.reduced)

theorem reduced_mem {N : ℕ} {k : ℤ} (hk : k ≠ 0) (hkn : k.natAbs ≤ N) :
    B.reduced k ∈ B.freqSet N := by
  have ha : |k| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hkn
  exact mem_image.mpr ⟨k, mem_erase.mpr ⟨hk, mem_Icc.mpr (abs_le.mp ha)⟩, rfl⟩

theorem freqSet_valid {N : ℕ} {i : ℕ × ℤ} (hi : i ∈ B.freqSet N) : B.Valid i := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
  exact B.reduced_valid (mem_erase.mp hk).1

def freqTrace : ℕ → ℤ
  | 0 => 2
  | 1 => -(B.a : ℤ)
  | j + 2 => -(B.a : ℤ) * freqTrace (j + 1) + B.b * freqTrace j

theorem freqTrace_eq : ∀ j : ℕ, (B.freqTrace j : ℝ) = (-B.α) ^ j + B.q ^ j
  | 0 => by norm_num [freqTrace]
  | 1 => by simp [freqTrace, B.hα]
  | j + 2 => by
    have hq : B.q ^ 2 = -(B.a : ℝ) * B.q + B.b := by nlinarith [B.neg_q_quad]
    have hα : (-B.α) ^ 2 = -(B.a : ℝ) * -B.α + B.b := by nlinarith [B.alpha_quad]
    rw [freqTrace, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_natCast, freqTrace_eq (j + 1), freqTrace_eq j,
      pow_add _ j 2, pow_add _ j 2, hq, hα, pow_succ, pow_succ]
    ring

theorem freqTrace_mod (j : ℕ) :
    B.freqTrace (j + 1) ≡ (-(B.a : ℤ)) ^ (j + 1) [ZMOD (B.b : ℤ)] := by
  induction j with
  | zero => simp [freqTrace]
  | succ j ih =>
    have hm : (B.b : ℤ) * B.freqTrace j ≡ 0 [ZMOD (B.b : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rw [freqTrace, pow_succ' _ (j + 1)]
    simpa only [add_zero] using (ih.mul_left (-(B.a : ℤ))).add hm

def numerator (i : ℕ × ℤ) : ℤ :=
  ((B.b : ℤ) * B.freqTrace i.1 - B.freqTrace (i.1 + 1)) * i.2

theorem theta_num (i : ℕ × ℤ) : (B.b : ℝ) * B.theta i = B.numerator i := by
  have hx : (B.b : ℝ) * ((1 + B.q) / B.q) = B.b + B.α := by
    have hq := B.q_pos
    field_simp
    nlinarith [B.hmul]
  have hy : (B.b : ℝ) * (1 - B.α⁻¹) = B.b - B.q := by
    have hα := B.alpha_pos
    field_simp
    nlinarith [B.hmul]
  rw [theta, slope, mul_add, mul_left_comm, hx, mul_left_comm (B.b : ℝ), hy,
    lam, mu, numerator]
  push_cast
  rw [B.freqTrace_eq, B.freqTrace_eq, pow_succ, pow_succ]
  ring

theorem bpos_real : (0 : ℝ) < B.b := by exact_mod_cast Nat.zero_lt_of_lt B.hb

theorem theta_integer (i : ℕ × ℤ) (hi : (B.b : ℤ) ∣ i.2) :
    ∃ z : ℤ, B.theta i = z := by
  obtain ⟨k, hk⟩ := hi
  refine ⟨((B.b : ℤ) * B.freqTrace i.1 - B.freqTrace (i.1 + 1)) * k, ?_⟩
  apply mul_left_cancel₀ B.bpos_real.ne'
  rw [B.theta_num, numerator, hk]
  push_cast
  ring

theorem theta_ne_int {i : ℕ × ℤ} (hi : B.Valid i) (z : ℤ) : B.theta i ≠ z := by
  intro he
  have h := B.theta_num i
  rw [he] at h
  have hd : (B.b : ℤ) ∣ B.numerator i := ⟨z, by exact_mod_cast h.symm⟩
  rw [numerator, sub_mul] at hd
  have hd' : (B.b : ℤ) ∣ B.freqTrace (i.1 + 1) * i.2 :=
    (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp hd
  have hr := (B.freqTrace_mod i.1).mul_right i.2
  have hc : IsCoprime (B.b : ℤ) ((-(B.a : ℤ)) ^ (i.1 + 1)) :=
    B.coprime.isCoprime.symm.neg_right.pow_right
  exact hi.2 (hc.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp
    (hr.symm.trans (Int.modEq_zero_iff_dvd.mpr hd'))))

def Shift (Φ : ℕ → ℝ → ℝ → ℂ) (Q : ℕ) : Prop :=
  ∀ l < Q, ∀ x y, (∃ z : ℤ, B.slope x y = z) →
    ‖Φ (l + 1) x y‖ = ‖Φ l (-x / B.q) (B.α⁻¹ * y)‖

private theorem lam_step (j : ℕ) (k : ℤ) :
    -B.lam (j, (B.b : ℤ) * k) / B.q = B.lam (j + 1, k) := by
  rw [div_eq_iff B.q_pos.ne']
  simp only [lam, Int.cast_mul, Int.cast_natCast, pow_succ, ← B.hmul]
  ring

private theorem mu_step (j : ℕ) (k : ℤ) :
    B.α⁻¹ * B.mu (j, (B.b : ℤ) * k) = B.mu (j + 1, k) := by
  rw [← div_eq_inv_mul, div_eq_iff B.alpha_pos.ne']
  simp only [mu, Int.cast_mul, Int.cast_natCast, pow_succ, ← B.hmul]
  ring

variable {Φ : ℕ → ℝ → ℝ → ℂ} {Q L N : ℕ} {δ : ℝ}

theorem shift_many (hs : B.Shift Φ Q) (j d : ℕ) (k : ℤ) (hQ : L + d ≤ Q) :
    ‖Φ (L + d) (B.lam (j, (B.b : ℤ) ^ d * k)) (B.mu (j, (B.b : ℤ) ^ d * k))‖ =
      ‖Φ L (B.lam (j + d, k)) (B.mu (j + d, k))‖ := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    let m := (B.b : ℤ) ^ d * k
    have hint := B.theta_integer (j, (B.b : ℤ) * m) (dvd_mul_right _ _)
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, hs (L + d) (by omega) _ _ hint,
      B.lam_step, B.mu_step, show j + (d + 1) = j + 1 + d by omega]
    exact ih (j + 1) (by omega)

theorem reduce_eq (hs : B.Shift Φ Q) (k : ℤ) (hQ : L + B.depth k ≤ Q) :
    ‖Φ (L + B.depth k) k k‖ = ‖Φ L (B.lam (B.reduced k)) (B.mu (B.reduced k))‖ := by
  have h := B.shift_many hs 0 (B.depth k) (B.reduced k).2 hQ
  rw [B.reduced_eq k, Nat.zero_add] at h
  simpa only [lam, mu, reduced, pow_zero, one_mul] using h

theorem reduce_bound (hs : B.Shift Φ Q) (hQ : L + N ≤ Q)
    (h : ∀ i ∈ B.freqSet N, ‖Φ L (B.lam i) (B.mu i)‖ ≤ δ)
    (k : ℤ) (hk : k ≠ 0) (hkn : k.natAbs ≤ N) :
    ‖Φ (L + B.depth k) k k‖ ≤ δ := by
  rw [B.reduce_eq hs k (by have := B.depth_le k; omega)]
  exact h _ (B.reduced_mem hk hkn)

end P61.Base
