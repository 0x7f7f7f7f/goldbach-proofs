import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierBound

/-!
A pair of closed paths with distinct weights gives a loss in a single
entry. Primitivity propagates the loss to all rows of a fixed power.
-/
noncomputable section
open scoped Classical
open Filter Topology
namespace AQ.Walk

variable {J : Type} [Fintype J] [DecidableEq J]
variable {P : Matrix J J ℝ} {Q : Matrix J J ℂ}

theorem lose_one (a b : J → ℝ) (h : ∀ i, a i ≤ b i) (j : J) {ε : ℝ}
    (h' : a j + ε ≤ b j) :
    (∑ i, a i) + ε ≤ ∑ i, b i := by
  have hh (i : J) : a i + (if i = j then ε else 0) ≤ b i := by
    split
    · next he => exact he.symm ▸ h'
    · simpa using h i
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)

theorem lose_pair (a : J → ℂ) (b : J → ℝ) (h : ∀ i, ‖a i‖ ≤ b i)
    (j k : J) (hne : j ≠ k) {ε : ℝ} (h' : ‖a j + a k‖ + ε ≤ b j + b k) :
    ‖∑ i, a i‖ + ε ≤ ∑ i, b i := by
  have sub : ({j,k} : Finset J) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff sub (f := a), ← Finset.sum_sdiff sub (f := b),
    Finset.sum_pair hne, Finset.sum_pair hne]
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [add_assoc]
  exact add_le_add (norm_sum_le_of_le _ fun i _ => h i) h'

theorem unit_gap (x : ℝ) (hx : |x| ≤ Real.pi) :
    ‖1 + Complex.exp ((x : ℂ) * Complex.I)‖ + (|x| / Real.pi) ^ 2 ≤ 2 := by
  let z := Complex.exp ((x : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have lo : 2 * (|x| / Real.pi) ≤ ‖z - 1‖ := by
    unfold z
    rw [mul_comm (x : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one]
    have hb : |x / 2| ≤ Real.pi / 2 := by rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]; gcongr
    have hi := Real.mul_abs_le_abs_sin hb
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hi
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    simp only [div_eq_mul_inv] at hi ⊢
    linarith only [hi]
  have para : ‖1 + z‖ ^ 2 + ‖z - 1‖ ^ 2 = 4 := by
    rw [add_comm (1 : ℂ), parallelogram_law_with_norm ℝ z 1, hz, norm_one]
    norm_num
  have hs := pow_le_pow_left₀ (by positivity) lo 2
  change ‖1 + z‖ + _ ≤ 2
  nlinarith only [para, hs, sq_nonneg (2 - ‖1 + z‖)]

theorem Mixing.row_loss (h : Mixing P) (b : Dom P Q)
    {d : ℕ} {δ ε : ℝ} (hd : ∀ i j, δ ≤ (P ^ d) i j) (he : 0 ≤ ε)
    (r : J) (hloss : ‖(Q ^ 2) r r‖ + ε ≤ (P ^ 2) r r) (i : J) :
    ∑ j, ‖(Q ^ (d+2)) i j‖ ≤ Real.exp (-(δ * ε)) := by
  let g : J → ℝ := fun k => ∑ j, ‖(Q ^ 2) k j‖
  have hr : g r + ε ≤ 1 := (lose_one _ _ (b.power 2 r) r hloss).trans_eq (h.rows 2 r)
  have hg (k : J) : (P ^ d) i k * g k ≤ (P ^ d) i k :=
    mul_le_of_le_one_right (h.nn_pow _ _ _) (h.sum_bound b 2 k)
  have ht : (P ^ d) i r * g r + δ * ε ≤ (P ^ d) i r := by
    refine (add_le_add_right (mul_le_mul_of_nonneg_right (hd i r) he) _).trans ?_
    rw [← mul_add]
    exact mul_le_of_le_one_right (h.nn_pow _ _ _) hr
  have hh := lose_one _ _ hg r ht
  rw [h.rows] at hh
  calc
    _ ≤ ∑ j, ∑ k, (P ^ d) i k * ‖(Q ^ 2) k j‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [pow_add, Matrix.mul_apply]
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b.power d i k) (norm_nonneg _)
    _ = ∑ k, (P ^ d) i k * g k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ -(δ * ε) + 1 := by linarith only [hh]
    _ ≤ Real.exp (-(δ * ε)) := Real.add_one_le_exp _

theorem Mixing.powers_loss (h : Mixing P) (b : Dom P Q)
    {m : ℕ} {c : ℝ} (hrow : ∀ i, ∑ j, ‖(Q ^ m) i j‖ ≤ c)
    (l k : ℕ) (i j : J) :
    ‖(Q ^ (m*k+l)) i j‖ ≤ c ^ k := by
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hrow i)
  induction k generalizing i with
  | zero => simpa only [Nat.mul_zero, zero_add, pow_zero] using h.control b l i j
  | succ k ih =>
    rw [Nat.mul_succ, add_comm (m*k), add_assoc, pow_add, Matrix.mul_apply, pow_succ']
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i) (pow_nonneg hc k))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ih t) (norm_nonneg _)


theorem Mixing.trace_gauss [Nonempty J] (h : Mixing P) {β : ℝ} (hβ : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Q : Matrix J J ℂ) (t : ℝ), Dom P Q →
        (∃ r, ‖(Q ^ 2) r r‖ + β * t ^ 2 ≤ (P ^ 2) r r) →
        ‖Matrix.trace (Q ^ n)‖ ≤ (Fintype.card J : ℝ) * Real.exp (-κ * ((n : ℝ) * t ^ 2)) := by
  obtain ⟨d, _, δ, hd, _, hminor⟩ := h.uniform_minor
  let m := d + 2
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨δ * β / (2 * (m : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*m)] with n hn Q t b hl
  obtain ⟨r, hr⟩ := hl
  have rows := h.row_loss b hminor (mul_nonneg hβ.le (sq_nonneg t)) r hr
  have hpow (i : J) := h.powers_loss b rows (n % m) (n/m) i i
  have hdn := Nat.div_add_mod n m
  have hmod := Nat.mod_lt n hm
  have hn' : (n : ℝ) ≤ 2 * (m : ℝ) * ((n / m : ℕ) : ℝ) := by
    have hl' : n ≤ 2 * m * (n / m) := by rw [mul_assoc]; omega
    exact_mod_cast hl'
  have hfac : (n : ℝ) / (2 * (m : ℝ)) ≤ ((n / m : ℕ) : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hn')
  have hentry (i : J) : ‖(Q ^ n) i i‖ ≤
      Real.exp (-(δ * β / (2 * (m : ℝ))) * ((n : ℝ) * t ^ 2)) := by
    specialize hpow i
    change ‖(Q ^ (m * (n/m) + n % m)) i i‖ ≤ _ at hpow
    rw [hdn, ← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hmul := mul_le_mul_of_nonneg_right hfac (show 0 ≤ δ * (β * t^2) by positivity)
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]
  refine (norm_sum_le_of_le Finset.univ (fun i _ => hentry i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end AQ.Walk
