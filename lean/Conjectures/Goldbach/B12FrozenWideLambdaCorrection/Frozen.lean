import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Drift

open Finset
noncomputable section
namespace FWL

def band (n : ℕ) := Ioc (B n) (Q n)

theorem band_card (n : ℕ) : (band n).card ≤ Q n := by
  unfold band; rw [Nat.card_Ioc]; omega

theorem band_gcd {n q : ℕ} (h : Good n) (hq : 0 < q) (hqn : q ≤ n) :
    ∑ a ∈ band n, (a.gcd q:ℝ) / a ≤ L n ^ 2 := by
  have hs : band n ⊆ Icc 1 (Q n) := by
    intro a ha; have := mem_Ioc.mp ha; apply mem_Icc.mpr; omega
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (h.gcd_sum h.qpos h.q_n hq hqn)

theorem band_sum_gcd {n q : ℕ} (h : Good n) (hq : 0 < q) (hqn : q ≤ n) :
    ∑ a ∈ band n, (a.gcd q:ℝ) ≤ Q n * L n ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (band_gcd h hq hqn) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have ha0 : 0 < a := Nat.zero_lt_of_lt (mem_Ioc.mp ha).1
  calc
    _ = (a:ℝ) * ((a.gcd q:ℝ) / a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ioc.mp ha).2) (by positivity)

theorem drift_total {n q x : ℕ} (h : Good n) (hq : 0 < q) (hqn : q ≤ n) (hx : x ≤ n) :
    ∑ a ∈ band n, mass n q a (x/a) ≤
      (∑ a ∈ band n, mass n q a (x / upper n a)) + 9 * L n ^ 4 * target n q := by
  have hT := h.nonneg
  have hM := h.m_pos
  have hτ := target_nn h q
  refine (sum_le_sum (fun a ha => drift_point h hq hqn hx (mem_Ioc.mp ha).1)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum,
    sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have h1 := (mul_le_mul_of_nonneg_left (band_gcd h hq hqn)
    (show 0 ≤ (n:ℝ) / M n by positivity)).trans
      (mul_le_mul_of_nonneg_right (target_main h q) (sq_nonneg _))
  have h2 : ((band n).card : ℝ) * (2*q) ≤ 2 * (target n q * L n ^ 2) := by
    have h0 := (target_product h q).trans (le_mul_of_one_le_right hτ (one_le_pow₀ h.one (n:=2)))
    have hc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (band_card n)) (show (0:ℝ)≤2*(q:ℝ) by positivity)
    linarith only [h0,hc]
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 3 * L n ^ 2)).trans
    (le_of_eq (by ring))

theorem shared_row {n q : ℕ} (h : Good n) (hq : 0 < q) (hqn : q ≤ n) :
    ∑ a ∈ band n, ∑ b ∈ range q, hit n q (a*b) ≤ 2 * q * (Q n:ℝ) * L n ^ 3 := by
  have hT := h.nonneg
  calc
    _ ≤ ∑ a ∈ band n, 2 * q * L n * (a.gcd q:ℝ) := by
      refine sum_le_sum fun a _ => (hit_row n a hq).trans ?_
      have hg : (1:ℝ) ≤ a.gcd q := by exact_mod_cast Nat.gcd_pos_of_pos_right a hq
      have hh := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) q)
      refine (mul_le_mul (h.divs _ hqn)
        (show (q:ℝ) * a.gcd q + q ≤ 2 * q * (a.gcd q:ℝ) by linarith only [hh])
        (by positivity) hT).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (band_sum_gcd h hq hqn) (by positivity : 0 ≤ 2*q*L n)).trans
        (le_of_eq (by ring))

theorem shared_column {n q y : ℕ} (h : Good n) (hq : 0 < q) (hqQ : q ≤ Q n)
    (hAP : AP n q) (hy : y ≤ n / B n) (s : Finset ℕ) (hs : s ⊆ band n) :
    ∑ a ∈ s, ∑ b ∈ range q, (err q b y)^2 * hit n q (a*b) ≤
    2 * (Q n:ℝ) * n.gcd q * ((n:ℝ) / B n) * L n ^ 2 := by
  have hT := h.nonneg
  have hg : (1:ℝ) ≤ n.gcd q := by exact_mod_cast Nat.gcd_pos_of_pos_right n hq
  have hgQ : (q:ℝ) ≤ Q n * (n.gcd q:ℝ) :=
    (Nat.cast_le.mpr hqQ).trans (le_mul_of_one_le_right (by positivity) hg)
  have h1 (b : ℕ) : ∑ a ∈ s, hit n q (a*b) ≤ L n * (2 * (Q n:ℝ) * n.gcd q) := by
    refine (hit_column s hq (fun _ ha => (mem_Ioc.mp (hs ha)).2) b).trans ?_
    exact mul_le_mul (h.divs _ (hqQ.trans h.q_n)) (by linarith only [hgQ]) (by positivity) hT
  have h2 := (hAP y (hy.trans (Nat.div_le_self _ _))).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hy).trans Nat.cast_div_le) hT)
  rw [sum_comm]
  calc
    _ ≤ ∑ b ∈ range q, (err q b y)^2 * (L n * (2 * (Q n:ℝ) * n.gcd q)) := by
      refine sum_le_sum fun b _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h1 b) (sq_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right h2
        (by positivity : 0 ≤ L n * (2 * (Q n:ℝ) * n.gcd q))).trans (le_of_eq (by ring))

theorem frozen_sq {n q x : ℕ} (h : Good n) (hq : 0 < q) (hqQ : q ≤ Q n)
    (hAP : AP n q) (hx : x ≤ n) :
    ∑ a ∈ band n, ∑ b ∈ range q, (err q b (x / upper n a))^2 * hit n q (a*b) ≤
      4 * ((Q n:ℝ) / J n * Q n * n.gcd q * ((n:ℝ) / B n)) * L n ^ 2 := by
  let s := range (Q n / J n + 1)
  have hs : ∀ a ∈ band n, a / J n ∈ s := fun a ha =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp ha).2))
  rw [← sum_fiberwise_of_maps_to (g:=fun a => a / J n) hs]
  calc
    _ ≤ ∑ _ ∈ s, 2 * (Q n:ℝ) * n.gcd q * ((n:ℝ) / B n) * L n ^ 2 := by
      refine sum_le_sum fun j _ => ?_
      let y := x / max (B n) ((j+1)*J n)
      have hy : y ≤ n / B n :=
        (Nat.div_le_div_right hx).trans (Nat.div_le_div_left (le_max_left _ _) h.bpos)
      refine le_trans ?_ (shared_column h hq hqQ hAP hy ((band n).filter (fun a => a / J n = j)) (filter_subset _ _))
      refine le_of_eq (sum_congr rfl fun a ha => ?_)
      have hja := (mem_filter.mp ha).2
      have hba := (mem_Ioc.mp (mem_filter.mp ha).1).1
      have he : y = x / upper n a := by
        unfold y; rw [← hja]
        change x / max (B n) (upper n a) = _
        rw [max_eq_right (hba.le.trans (upper_close h a).1.le)]
      rw [he]
    _ ≤ _ := by
      have hj : 0 < (J n:ℝ) := by exact_mod_cast h.jpos
      have h1 : 1 ≤ (Q n:ℝ) / J n :=
        (le_div_iff₀ hj).mpr (by rw [one_mul]; exact Nat.cast_le.mpr (h.j_b.trans h.b_q))
      have h2 : (s.card:ℝ) ≤ 2 * ((Q n:ℝ) / J n) := by
        unfold s
        rw [card_range,Nat.cast_add,Nat.cast_one]
        linarith only [h1,show ((Q n / J n:ℕ):ℝ) ≤ (Q n:ℝ) / J n from Nat.cast_div_le]
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right h2 (by positivity :
        0 ≤ 2 * (Q n:ℝ) * n.gcd q * ((n:ℝ) / B n) * L n ^ 2)).trans (le_of_eq (by ring))

end FWL
