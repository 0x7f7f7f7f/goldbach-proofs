import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.APBand
open Finset
open scoped ComplexConjugate
noncomputable section
namespace FWL

def RamB (q : ℕ) : Prop :=
  ∀ a : ℕ, ‖ram q a‖ ≤ ∑ d ∈ q.divisors.filter (fun d => d ∣ a), (d : ℝ)

def Dens (n q : ℕ) : Prop :=
  ‖D n (U n) (B n) q‖ ≤ (M n)⁻¹ ∧
  ‖D n (U n) (B n) q‖ ≤ L n ^ 5 / (q : ℝ) ∧
  ‖D n (B n) (Q n) q‖ ≤ L n ^ 5 / (q : ℝ)

theorem r_hit_le_of_le {q : ℕ} (hr : RamB q) {n m : ℕ} (h : n ≤ m) :
    ‖R n q m‖ ≤ hit n q m := by
  unfold R
  simp only [z_diff q _ h]
  refine (hr (m-n)).trans ?_
  rw [sum_filter]
  refine le_of_eq (sum_congr rfl fun d _ => ?_)
  have he : d ∣ m - n ↔ m ≡ n [MOD d] :=
    ⟨fun hd => ((Nat.modEq_iff_dvd' h).mpr hd).symm, fun hd => hd.symm.dvd'⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (he.mp h1)).elim
  · exact (h1 (he.mpr h2)).elim
  · rfl

theorem r_hit_le {q : ℕ} (hr : RamB q) (n m : ℕ) :
    ‖R n q m‖ ≤ hit n q m := by
  rcases le_total n m with h|h
  · exact r_hit_le_of_le hr h
  have he : R n q m = conj (R m q n) := by
    simp only [R,map_sum,map_mul,starRingEnd_self_apply,mul_comm (conj _)]
  have ht : hit n q m = hit m q n := by
    refine sum_congr rfl fun d _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · rfl
  rw [he,RCLike.norm_conj,ht]
  exact r_hit_le_of_le hr h

theorem ram_gc {n q : ℕ} (h : Good n) (hq : 0 < q) (hqn : q ≤ n) (hr : RamB q) :
    ‖ram q n‖ ≤ L n * n.gcd q := by
  refine (hr n).trans ?_
  calc
    _ ≤ ∑ _ ∈ q.divisors.filter (fun d => d ∣ n), (n.gcd q:ℝ) := by
      refine sum_le_sum fun d hd => Nat.cast_le.mpr ?_
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq)
        (Nat.dvd_gcd (mem_filter.mp hd).2 (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans
        (h.divs _ hqn)) (Nat.cast_nonneg _)

theorem r_block {n q : ℕ} (h : Good n) (hq : 0 < q) (hr : RamB q) (a x : ℕ) :
    ‖blockErr n q x a (R n q) (ram q a / q.totient * conj (ram q n))‖ ≤
      mass n q a (x/a) + 2 * U n * L n * q := by
  have hc : ‖ram q a / q.totient * conj (ram q n)‖ ≤ (q:ℝ) := by
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_mul_of_nonneg_right (ram_ratio hq a) (norm_nonneg _)).trans <|
      by rw [one_mul]; exact (ram_card _ _).trans (Nat.cast_le.mpr (Nat.totient_le _))
  refine (blockErr_le h _ _ _ _ _ q hc (r_le n q)).trans ?_
  refine add_le_add ((norm_sum_le _ _).trans ?_) le_rfl
  exact sum_le_sum fun b _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (r_hit_le hr n _) (abs_nonneg _)

theorem r_ap_sum {n q x : ℕ} (h : Good n) (hq : 0 < q) (hqQ : q ≤ Q n)
    (hAP : AP n q) (hr : RamB q) (hx : x ≤ n) :
    ‖∑ a ∈ band n, (wt n a:ℂ) *
      blockErr n q x a (R n q) (ram q a / q.totient * conj (ram q n))‖ ≤
      L n ^ 7 * target n q := by
  have hT := h.nonneg
  have ht := target_nn h q
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ band n, L n * (mass n q a (x/a) + 2 * U n * L n * q) := by
      refine sum_le_sum fun a ha => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (h.wt_le ((mem_Ioc.mp ha).2.trans h.q_n)) (r_block h hq hr _ _)
        (norm_nonneg _) hT
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      have h1 : ((band n).card : ℝ) * (2 * U n * L n * q) ≤ 2 * L n * target n q := by
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (band_card n)) (by positivity :
          0 ≤ 2 * U n * L n * q)).trans ?_
        exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (target_trim h q)
          (show 0 ≤ 2 * L n by positivity))
      refine (mul_le_mul_of_nonneg_left (add_le_add (mass_bound h hq hqQ hAP hx) h1) hT).trans ?_
      rw [← add_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ ht
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 2 ≤ 6))
        (by norm_num : (0:ℝ)≤2)
      have h3 := mul_le_mul_of_nonneg_right h.big (by positivity : 0 ≤ L n ^ 6)
      linarith only [h2,h3,show 0 ≤ L n ^ 6 by positivity]

def princ (n q m : ℕ) : ℂ :=
  D n (U n) (B n) q * ((f n (B n) (Q n) m : ℂ) * R n q m)

theorem principal_prefix {n q x : ℕ} (h : Good n) (hq : 0 < q) (hqQ : q ≤ Q n)
    (hAP : AP n q) (hr : RamB q) (hd : Dens n q) (hx : x ≤ n) :
    ‖∑ m ∈ Icc 1 x, princ n q m‖ ≤ L n ^ 13 * (target n q / q) := by
  have hT := h.nonneg
  have hM := h.m_pos
  have ht := target_nn h q
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have he := f_model n q (B n) (Q n) x hq (R n q) (conj (ram q n))
    (fun a k => r_mod hq n a k) (r_perm n q)
  unfold princ
  rw [← mul_sum, he, mul_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,RCLike.norm_conj]
  have h1 := mul_le_mul hd.2.1 (r_ap_sum h hq hqQ hAP hr hx) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul hd.1
    (mul_le_mul (mul_le_mul (Nat.cast_le.mpr hx) hd.2.2 (norm_nonneg _) (by positivity))
      (ram_gc h hq (hqQ.trans h.q_n) hr) (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)
  refine (add_le_add h1 h2).trans ?_
  calc
    _ = L n ^ 12 * (target n q / q) +
      L n ^ 6 * ((n / M n * n.gcd q) / q) := by ring
    _ ≤ (L n ^ 12 + L n ^ 6) * (target n q / q) := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (target_g h q) hqR.le) (by positivity))
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h.big (by positivity : 0 ≤ L n ^ 12)
      linarith only [h3, pow_le_pow_right₀ h.one (by decide : 6 ≤ 12),show 0 ≤ L n ^ 12 by positivity]

end FWL
