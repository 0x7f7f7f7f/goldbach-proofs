import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Basic

noncomputable section
namespace B12P.Core
open Finset Filter

def Z (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 192 : ℝ)
def Green (n : ℕ) : Prop := 4 ≤ n ∧ 1 ≤ L n ∧ T n ^ 500 ≤ Z n

theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

lemma tendsto_J : Tendsto J atTop atTop :=
  tendsto_atTop_mono (f := L) (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_L

theorem eventually_green : ∀ᶠ n : ℕ in atTop, Green n := by
  let a : ℝ := 1 / 192000
  have ha : 0 < a := by unfold a; norm_num
  obtain ⟨C,hC,hd⟩ := GBNZ.card_divisors_le_rpow ha
  have hl := (isLittleO_log_rpow_atTop ha).def zero_lt_one
  have hx := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := (tendsto_rpow_atTop ha).comp hx
  filter_upwards [eventually_ge_atTop (4:ℕ),tendsto_L.eventually (eventually_ge_atTop 1),
    hx.eventually hl,hp.eventually (eventually_ge_atTop (2 + C))] with n hn hl1 hl2 hbig
  change 2 + C ≤ (n : ℝ)^a at hbig
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nn n),
    abs_of_nonneg (by positivity),one_mul] at hl2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx1 := Real.one_le_rpow hn1 ha.le
  have hd' : (((range (n+1)).sup fun d => d.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ)^a := by
    obtain ⟨d,hdi,he⟩ := Finset.exists_mem_eq_sup (range (n+1))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) (fun d => d.divisors.card)
    rw [he]
    rcases d.eq_zero_or_pos with hd0|hd0
    · rw [hd0]
      simp only [Nat.divisors_zero,card_empty,Nat.cast_zero]
      positivity
    have hdn : d ≤ n := Nat.le_of_lt_succ (mem_range.mp hdi)
    exact (hd d hd0.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdn) ha.le) hC.le)
  have hT : T n ≤ (n : ℝ)^a * (n : ℝ)^a := by
    calc
      _ ≤ (2 + C) * (n : ℝ)^a := by
        unfold T L
        linarith only [hl2,hx1,hd']
      _ ≤ _ := mul_le_mul_of_nonneg_right hbig (by positivity)
  refine ⟨hn,hl1,(pow_le_pow_left₀ (T_pos n).le hT 500).trans_eq ?_⟩
  rw [← Real.rpow_add (by positivity),← Real.rpow_mul_natCast (by positivity)]
  unfold a Z
  norm_num

lemma Green.one {n : ℕ} (h : Green n) : 1 ≤ n := by have := h.1; omega

lemma Green.power {n k : ℕ} (h : Green n) (hk : k ≤ 500) : T n ^ k ≤ Z n :=
  (pow_le_pow_right₀ (T_one n) hk).trans h.2.2

lemma Z_pos {n : ℕ} (h : 1 ≤ n) : 0 < Z n := by unfold Z; positivity

lemma Z_small {n : ℕ} (h : 1 ≤ n) : Z n ≤ (n : ℝ) ^ (1 / 64 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by norm_num)

lemma Z_P {n : ℕ} (h : 1 ≤ n) : Z n ≤ (P₀ n : ℝ) + 1 :=
  (Z_small h).trans (Nat.lt_floor_add_one _).le

lemma Z_S {n : ℕ} (h : 1 ≤ n) : Z n ≤ S n := by
  refine (Z_small h).trans ?_
  calc
    _ = ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.lt_floor_add_one _).le (by norm_num)

lemma Z_n {n : ℕ} (h : 1 ≤ n) : Z n ≤ n :=
  Real.rpow_le_self_of_one_le (by exact_mod_cast h) (by norm_num)

lemma cut_B₂ (n : ℕ) : (B₂ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
lemma cut_B₁ (n : ℕ) : (B₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
lemma cut_U (n : ℕ) : (U n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
lemma cut_P (n : ℕ) : (P₀ n : ℝ) ≤ (n : ℝ) ^ (1 / 64 : ℝ) := Nat.floor_le (by positivity)

lemma Z_BU {n : ℕ} (h : 1 ≤ n) : Z n * ((B₂ n : ℝ) * (U n : ℝ)) ≤ n := by
  have hZ := Z_pos h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (cut_B₂ n) (cut_U n)
    (by positivity) (by positivity)) hZ.le).trans ?_
  unfold Z
  simp only [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
  exact Real.rpow_le_self_of_one_le (by exact_mod_cast h) (by norm_num)

lemma BP_le {n B : ℕ} (h : 1 ≤ n) (hB : B ≤ B₂ n) : B * P₀ n ≤ n := by
  have l : (B : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    (Nat.cast_le.mpr hB).trans (cut_B₂ n)
  have hh := mul_le_mul l (cut_P n) (by positivity) (by positivity)
  rw [← Real.rpow_add (by positivity)] at hh
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact hh.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast h) (by norm_num))

def extra (n B : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * Real.sqrt (B : ℝ) + (U n : ℝ) * (B : ℝ)

lemma extra_nn (n B : ℕ) : 0 ≤ extra n B := by unfold extra; positivity

def Pair (n B B' : ℕ) : Prop :=
  U n ≤ B ∧ B ≤ B₂ n ∧ U n ≤ B' ∧ B' ≤ B₂ n ∧ (B ≤ B₁ n ∨ B' ≤ B₁ n)

lemma Pair.symm {n B B' : ℕ} (hp : Pair n B B') : Pair n B' B :=
  ⟨hp.2.2.1,hp.2.2.2.1,hp.1,hp.2.1,hp.2.2.2.2.symm⟩

lemma pair_sqrt {n B B' : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : (B : ℝ) ≤ n ^ a) (hb : (B' : ℝ) ≤ n ^ b)
    (hab : 1 / 192 + (a + 1 / 64) + (1 / 2 + b * (1 / 2)) ≤ 1) :
    Z n * ((B : ℝ) * P₀ n) * (Real.sqrt n * Real.sqrt B') ≤ n := by
  have hZ := Z_pos hn
  have hc : Real.sqrt (B' : ℝ) ≤ Real.sqrt ((n : ℝ) ^ b) := Real.sqrt_le_sqrt hb
  calc
    _ ≤ Z n * ((n:ℝ)^a * (n:ℝ)^(1/64:ℝ)) * (Real.sqrt n * Real.sqrt ((n:ℝ)^b)) := by
      have := cut_P n
      gcongr
    _ ≤ _ := by
      unfold Z
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
      simp only [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) hab

lemma pair_cost {n B B' : ℕ} (hn : 1 ≤ n) (hp : Pair n B B') :
    Z n * ((B : ℝ) * P₀ n) * extra n B' ≤ 2 * (n : ℝ) := by
  have hB := (Nat.cast_le.mpr hp.2.1).trans (cut_B₂ n)
  have hB' := (Nat.cast_le.mpr hp.2.2.2.1).trans (cut_B₂ n)
  have hZ := Z_pos hn
  have h1 : Z n * ((B : ℝ) * P₀ n) * (Real.sqrt n * Real.sqrt B') ≤ n := by
    rcases hp.2.2.2.2 with h|h
    · exact pair_sqrt hn ((Nat.cast_le.mpr h).trans (cut_B₁ n)) hB' (by norm_num)
    · exact pair_sqrt hn hB ((Nat.cast_le.mpr h).trans (cut_B₁ n)) (by norm_num)
  have h2 : Z n * ((B : ℝ) * P₀ n) * ((U n : ℝ) * B') ≤ n := by
    calc
      _ ≤ Z n * ((n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/64:ℝ)) *
          ((n:ℝ)^(1/16:ℝ) * (n:ℝ)^(1/3:ℝ)) := by
        have hP := cut_P n
        have hU := cut_U n
        gcongr
      _ ≤ _ := by
        unfold Z
        simp only [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
        exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
  rw [extra,mul_add,two_mul]
  exact add_le_add h1 h2

end B12P.Core
