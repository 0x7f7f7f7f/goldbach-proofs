import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Groups
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Simple

noncomputable section
open scoped Classical
namespace ERL

variable {m n a b : L}

theorem ip_mu_kappa (b : L) : ip kappa b = 2 * b 6 := by
  have hk : kappa = ![6,3,4,2,5,4,3] := by decide +kernel
  simp [ip, D, hk, Fin.sum_univ_succ]
  ring

theorem mu_six (d : ℕ) : mu d 6 = -(d : ℤ) := by
  have hk : kappa 6 = 3 := by decide
  have he : eps (d % 3) 6 = ((d % 3 : ℕ) : ℤ) := by
    have h : ∀ r : Fin 3, eps r.val 6 = (r.val : ℤ) := by decide +kernel
    exact h ⟨d % 3, Nat.mod_lt _ (by decide)⟩
  rw [mu, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, hk, he]
  omega

theorem mu_inj : Function.Injective mu := by
  intro d f h
  have he := congrFun h 6
  rw [mu_six, mu_six] at he
  omega

private theorem mu_pairing (d : ℕ) (a : L) :
    ip (mu d) a = -((d / 3 : ℕ) : ℤ) * (2 * a 6) - ip (eps (d % 3)) a := by
  rw [mu, ip_sub_left, ip_neg_left, ← Nat.cast_smul_eq_nsmul ℤ, ip_smul_left, ip_mu_kappa,
    neg_mul]

theorem mu_ip (d : ℕ) (ha : out a) :
    ip (mu d) a = -2 * ((d / 3 : ℕ) : ℤ) - ip (eps (d % 3)) a := by
  rw [mu_pairing, ha.2]
  ring

theorem mu_small (d : ℕ) : Small (mu d) := by
  have he : ∀ r : Fin 3,
      (∀ i : Fin 6, 0 ≤ -ip (eps r.val) (e i.castSucc)) ∧ -ip (eps r.val) beta ≤ 1 := by
    decide +kernel
  obtain ⟨h, hb⟩ := he ⟨d % 3, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro i
    have hz : e i.castSucc 6 = 0 := by revert i; decide
    rw [mu_pairing, hz, mul_zero, mul_zero, zero_sub]
    exact h i
  · rw [mu_pairing, show beta 6 = 0 by decide, mul_zero, mul_zero, zero_sub]
    exact hb

private theorem sum_simple (m b : L) : ip m b = ∑ i, b i * ip m (e i) := by
  rw [ip_comm, ← simple_sum_ip]
  simp_rw [ip_comm m]

-- The marks of beta force all Levi pairings to vanish except possibly at 3 and 5.
private theorem small_shape (h : Small m) :
    ∃ p q r : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 ∧ 2 * m 6 = 2 * p + 4 * q + 3 * r ∧
      ∀ b : L, ip m b = b 3 * p + b 5 * q + b 6 * r := by
  have h₀ : 0 ≤ ip m (e 0) := h.1 0
  have h₁ : 0 ≤ ip m (e 1) := h.1 1
  have h₂ : 0 ≤ ip m (e 2) := h.1 2
  have h₃ : 0 ≤ ip m (e 3) := h.1 3
  have h₄ : 0 ≤ ip m (e 4) := h.1 4
  have h₅ : 0 ≤ ip m (e 5) := h.1 5
  have hb := h.2
  rw [sum_simple] at hb
  simp [beta, I, Fin.sum_univ_succ] at hb
  have hz : ip m (e 0) = 0 ∧ ip m (e 1) = 0 ∧ ip m (e 2) = 0 ∧ ip m (e 4) = 0 := by
    omega
  obtain ⟨z₀, z₁, z₂, z₄⟩ := hz
  have hh (b : L) :
      ip m b = b 3 * ip m (e 3) + b 5 * ip m (e 5) + b 6 * ip m (e 6) := by
    rw [sum_simple]
    simp [I, Fin.sum_univ_succ, z₀, z₁, z₂, z₄, add_assoc]
  refine ⟨ip m (e 3), ip m (e 5), ip m (e 6), h₃, h₅, by omega, ?_, hh⟩
  rw [← ip_mu_kappa, ip_comm, hh]
  rfl

theorem mu_out (d : ℕ) (ha : out a) : ip (mu d) a ≤ 0 := by
  obtain ⟨p, q, r, hp, hq, hpq, h6, hm⟩ := small_shape (mu_small d)
  rw [mu_six] at h6
  have h₃ : a 3 ≤ 2 := (coord_bound ha.1 3).2
  have h₅ : a 5 ≤ 2 := (coord_bound ha.1 5).2
  have h₁ := mul_le_mul_of_nonneg_right h₃ hp
  have h₂ := mul_le_mul_of_nonneg_right h₅ hq
  rw [hm, ha.2, one_mul]
  omega

theorem small_levi (h : Small m) (hb : levi b) : ip m b ≤ deg b := by
  obtain ⟨p, q, r, hp, hq, hpq, _, hm⟩ := small_shape h
  rw [hm, hb.2, zero_mul, add_zero, deg]
  split
  · rename_i hn
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (rt_neg_coord hb.1 hn 3) hp)
      (mul_nonpos_of_nonpos_of_nonneg (rt_neg_coord hb.1 hn 5) hq)
  · have h₃ : b 3 ≤ 1 := (levi_bound hb 3).2
    have h₅ : b 5 ≤ 1 := (levi_bound hb 5).2
    have h₁ := mul_le_mul_of_nonneg_right h₃ hp
    have h₂ := mul_le_mul_of_nonneg_right h₅ hq
    omega

-- The three possible pairs (p,q) have distinct values of 2*p + 4*q modulo 3.
private theorem small_ext (hm : Small m) (hn : Small n) (hs : m 6 = n 6) : m = n := by
  obtain ⟨p, q, r, hp, hq, hpq, h6, h⟩ := small_shape hm
  obtain ⟨p', q', r', hp', hq', hpq', h6', h'⟩ := small_shape hn
  have hc : p = p' ∧ q = q' ∧ r = r' := by omega
  obtain ⟨rfl, rfl, rfl⟩ := hc
  by_contra hne
  have pos := norm_pos (m - n) (sub_ne_zero.mpr hne)
  have hz : ip (m - n) (m - n) = 0 := by rw [ip_sub_left, h, h', sub_self]
  unfold ip at hz
  omega

theorem small_class (h : Small m) :
    (∃ d, m = mu d) ∨ ((∀ a, out a → 0 ≤ ip m a) ∧ 1 ≤ ip m theta) := by
  by_cases hs : m 6 ≤ 0
  · left
    refine ⟨(-m 6).toNat, small_ext h (mu_small _) ?_⟩
    rw [mu_six, Int.toNat_of_nonneg (by omega), neg_neg]
  right
  obtain ⟨p, q, r, hp, hq, hpq, h6, hm⟩ := small_shape h
  have hr : 0 ≤ r := by omega
  constructor
  · intro a ha
    have hpos : 0 < ht a := by
      rcases lt_or_gt_of_ne (root_ht_ne ha.1) with hn | hn
      · have h₆ := rt_neg_coord ha.1 hn 6
        rw [ha.2] at h₆
        omega
      · exact hn
    rw [hm, ha.2, one_mul]
    exact add_nonneg (add_nonneg (mul_nonneg (rt_pos ha.1 hpos 3) hp)
      (mul_nonneg (rt_pos ha.1 hpos 5) hq)) hr
  · rw [hm]
    change 1 ≤ 2 * p + 2 * q + 1 * r
    omega

end ERL
