import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Balance

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

lemma q_pos (K : Type) [Field K] [Fintype K] : 0 < q K := lt_of_lt_of_le one_pos (q_ge K)
lemma amp_ge (K : Type) [Field K] [Fintype K] : 1 ≤ amplitude K := (q_ge K).trans (amplitude_q K)
lemma amp_pos (K : Type) [Field K] [Fintype K] : 0 < amplitude K := one_pos.trans_le (amp_ge K)

def cost (K : Type) [Field K] [Fintype K] := (14 * amplitude K + 3) * q K

lemma cost_ge (K : Type) [Field K] [Fintype K] : 1 ≤ cost K := by
  have hh := amp_ge K
  exact one_le_mul_of_one_le_of_one_le (by linarith) (q_ge K)

def Bdd (A : Profile K R) (b : ℝ) := ∀ a : Address K, ‖A a‖ ≤ b

variable {A : Profile K R} {b : ℝ} {L : ℕ}

lemma Bdd.nonneg (h : Bdd A b) : 0 ≤ b := (norm_nonneg (A (0,none))).trans (h _)

lemma Bdd.out (h : Bdd A b) (t : ℕ) : ‖outward A t‖ ≤ b := by
  cases t with
  | zero => rw [outward, norm_zero]; exact h.nonneg
  | succ _ => exact h _

lemma Bdd.src (h : Bdd A b) (t : ℕ) : ‖source A t‖ ≤ q K * b := by
  cases t with
  | zero => exact (h _).trans (le_mul_of_one_le_left h.nonneg (q_ge K))
  | succ n =>
    rw [source, W_norm, incoming]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ => h (n,some u)).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]

lemma Bdd.input (h : Bdd A b) (ha : Good A) (t : ℕ) : ‖feed A t‖ ≤ 2 * (q K * b) := by
  rw [feed, two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((mass_norm (ha.source t)).trans (h.src _))
    ((mass_norm (ha.outward t)).trans ((h.out _).trans (le_mul_of_one_le_left h.nonneg (q_ge K)))))

lemma Bdd.mass_core (h : Bdd A b) (ha : Good A) (hw : Within A L) (hz : Balanced A L)
    (t : ℕ) : ‖mass (core π A t)‖ ≤ 3 * (q K * b) := by
  have hb := h.nonneg
  have ht := lead_bound π hw hz (by positivity) (h.input ha) t
  rw [← sub_add_cancel (mass (core π A t)) (mass (source A t))]
  refine (norm_add_le _ _).trans ((add_le_add ht ((mass_norm (ha.source t)).trans (h.src _))).trans ?_)
  linarith

lemma Bdd.drive_le (h : Bdd A b) {t k : ℕ} (ht : t ≤ k) :
    ‖drive π A t‖ ≤ ((k:ℝ)+1)*(q K * b) := by
  have hb := h.nonneg
  have he : (↑(t/2) : ℝ) ≤ (k:ℝ) := by exact_mod_cast (show t/2 ≤ k by omega)
  rw [drive]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, one_mul, add_comm _ (q K*b)]
  refine add_le_add (h.src t) ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum fun i _ => (back_norm π (t-1-i) (outward A (t-2*(i+1)))).trans
    (mul_le_mul_of_nonneg_left (h.out _) (q_pos K).le)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

lemma Bdd.pair_le (h : Bdd A b) (hp : ResolventBound π) (t : ℕ)
    (F : Vec R) (hr : Regular F) (hz : total F = 0) :
    ‖⟪core π A t, F⟫_ℂ‖ ≤ (((t:ℝ)+1)^3 * (14 * amplitude K) * (q K*b)) * ‖F‖ := by
  have hb := h.nonneg
  have hq := q_pos K
  have hc := amp_pos K
  rw [(core_renew π A).pair t hr.scale]
  refine (norm_sum_le _ _).trans ?_
  let x := ((t:ℝ)+1)
  have hx : 0 < x := by unfold x; positivity
  let y := x * (q K*b) * (x * (14*amplitude K) * ‖F‖)
  have hy : 0 ≤ y := by unfold y; positivity
  refine (sum_le_card_nsmul _ _ y fun i hi => ?_).trans ?_
  · have hi' := mem_range.mp hi
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul (h.drive_le π (Nat.sub_le _ _)) ((hp F hr hz i).trans ?_)
      (norm_nonneg _) (by positivity)
    have hl : (i:ℝ) ≤ t := by exact_mod_cast (show i ≤ t by omega)
    dsimp [x]
    gcongr
  · rw [card_range, nsmul_eq_mul]
    have he : (↑(t/2+1) : ℝ) ≤ x := by
      dsimp [x]
      exact_mod_cast (show t/2+1 ≤ t+1 by omega)
    refine (mul_le_mul_of_nonneg_right he hy).trans ?_
    dsimp [y, x]
    exact le_of_eq (by ring)

theorem core_bound (hp : ResolventBound π) (ha : Good A) (hw : Within A L) (hz : Balanced A L)
    (h : Bdd A b) {t k : ℕ} (ht : t ≤ k) :
    ‖core π A t‖ ≤ ((k:ℝ)+1)^3 * cost K * b := by
  have hb := h.nonneg
  have hq := q_pos K
  have hc := amp_pos K
  have ht' : (t:ℝ) ≤ k := by exact_mod_cast ht
  have hrg : Regular (core π A t) := ha.run π t (0,none)
  refine (split_norm hrg (by positivity) (h.pair_le π hp t)).trans ?_
  calc
    _ ≤ ((k:ℝ)+1)^3 * (14 * amplitude K) * (q K*b) +
        ((k:ℝ)+1)^3 * (3 * (q K * b)) := by
      refine add_le_add (by gcongr) ((h.mass_core π ha hw hz t).trans ?_)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))
    _ = _ := by unfold cost; ring

end Shell
