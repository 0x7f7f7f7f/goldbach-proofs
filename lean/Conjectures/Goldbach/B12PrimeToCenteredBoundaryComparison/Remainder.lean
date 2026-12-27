import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Projection

noncomputable section
namespace B12P.Core
open Finset

def mainCost (n q : ℕ) : ℝ := (n : ℝ) * Nat.gcd n q / ((q : ℝ) * S n)
lemma mainCost_nn (n q : ℕ) : 0 ≤ mainCost n q := by
  have := S_pos n
  unfold mainCost
  positivity
lemma apCost_eq (n B q : ℕ) : apCost n B q = mainCost n q + extra n B := by
  unfold apCost mainCost extra
  ring
lemma apCost_nn (n B q : ℕ) : 0 ≤ apCost n B q := by
  rw [apCost_eq]
  exact add_nonneg (mainCost_nn _ _) (extra_nn _ _)

lemma count_split {n q : ℕ} (hq : 0 < q) (X j d : ℕ) :
    mu d * countMain n q X (d * j) =
    ∑ g ∈ (Nat.gcd n q).divisors, if Nat.gcd (d * j) q = g then
      ((X : ℝ) * g / ((q : ℝ) * j)) * (mu d / (d : ℝ)) else 0 := by
  have hg := Nat.gcd_pos_of_pos_right n hq
  rw [sum_ite_eq,countMain]
  by_cases hd : Nat.gcd (d * j) q ∣ n
  · have hmem : Nat.gcd (d * j) q ∈ (Nat.gcd n q).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd (Nat.gcd_dvd_right _ _),hg.ne'⟩
    rw [ite_eq_left hd,ite_eq_left hmem,Nat.cast_mul]
    ring
  · have hmem : Nat.gcd (d * j) q ∉ (Nat.gcd n q).divisors :=
      fun h => hd ((Nat.dvd_of_mem_divisors h).trans (Nat.gcd_dvd_left _ _))
    rw [ite_eq_right hd,ite_eq_right hmem,mul_zero]

lemma count_main_bound {K : ℝ} (hK : Harm K) {n q X : ℕ}
    (hn : 1 ≤ n) (hq : 0 < q) (hqn : q ≤ n) (hX : X ≤ n) (j B : ℕ) :
    |∑ d ∈ Ioc (U n) B, mu d * countMain n q X (d * j)| ≤
      2 * K * T n ^ 3 * mainCost n q / j := by
  have hs := S_pos n
  have ht := T_pos n
  have hk := hK.1
  have hu := tau_nn q
  have he : (∑ d ∈ Ioc (U n) B, mu d * countMain n q X (d * j)) =
      ∑ g ∈ (Nat.gcd n q).divisors, ((X : ℝ) * g / ((q : ℝ) * j)) *
        (∑ d ∈ (Ioc (U n) B).filter (fun d => Nat.gcd (d * j) q = g), mu d / (d : ℝ)) := by
    simp only [count_split hq,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
  rw [he]
  refine (sum_div_bound _ (Subset.refl _) _
    (show 0 ≤ ((n : ℝ) * Nat.gcd n q / ((q : ℝ) * j)) * (2 * K * tau q ^ 2 / S n)
      by positivity) ?_).trans ?_
  · intro g hg
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (X : ℝ) * g / ((q : ℝ) * j))]
    refine mul_le_mul ?_ (gcd_harm hK (n := n) hq j g B) (abs_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul (by exact_mod_cast hX) (by exact_mod_cast Nat.divisor_le hg)
        (by positivity) (by positivity)) (by positivity)
  · have hg : tau (Nat.gcd n q) ≤ T n := tau_T (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _))
    have hqt := tau_T hqn
    calc
      _ ≤ T n * (((n : ℝ) * Nat.gcd n q / ((q : ℝ) * j)) * (2 * K * T n ^ 2 / S n)) := by gcongr
      _ = _ := by unfold mainCost; ring

lemma proj_AP {K : ℝ} (hK : Harm K) {n q X j : ℕ} (hn : 1 ≤ n)
    (hq : 0 < q) (hqn : q ≤ n) (hX : X ≤ n) (hj : 1 ≤ j) (B : ℕ) :
    |lin X (residue n q) (proj n B j)| ≤ 2 * K * T n ^ 3 * mainCost n q / j + B := by
  rw [lin_proj]
  simp only [lin_AP]
  let z := ∑ d ∈ Ioc (U n) B, mu d * countMain n q X (d * j)
  have herr : |(∑ d ∈ Ioc (U n) B, mu d * AP n q X (hit (d * j))) - z| ≤ (B : ℝ) := by
    unfold z
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ Ioc (U n) B, (1 : ℝ) := by
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := Nat.zero_lt_of_lt (mem_Ioc.mp hd).1
        rw [← mul_sub,abs_mul]
        exact mul_le_one₀ (Gcd.mu_bound _) (abs_nonneg _)
          (AP_hit (Nat.mul_pos hd0 hj) hq n X)
      _ ≤ _ := by simp [Nat.sub_le]
  have hmain : |z| ≤ 2 * K * T n ^ 3 * mainCost n q / j := count_main_bound hK hn hq hqn hX j B
  rw [← sub_add_cancel (∑ d ∈ Ioc (U n) B, mu d * AP n q X (hit (d * j))) z]
  exact (abs_add_le _ _).trans ((add_le_add herr hmain).trans_eq (add_comm _ _))

lemma ap_sum_bound {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (B : ℕ) :
    (∑ j ∈ Icc 1 (P₀ n), (c / j + (B : ℝ))) ≤ c * T n + (U n : ℝ) * B := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hp := P_U hn
  simp only [Nat.add_sub_cancel]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((harmonic (P_n hn)).trans (J_T n)) hc)
  rw [mul_sum]
  exact sum_le_sum fun j _ => le_of_eq (by ring)

theorem R_AP {K : ℝ} (hK : Harm K) {n q X B : ℕ} (hn : 1 ≤ n)
    (hq : 0 < q) (hqn : q ≤ n) (hX : X ≤ n) (hB : B ≤ n) :
    |AP n q X (R n B)| ≤ 14 * K * T n ^ 40 * apCost n B q := by
  let c := 2 * K * T n ^ 3 * mainCost n q
  let M := fun j : ℕ => c / j + (B : ℝ)
  have hK1 := hK.1
  have hT := T_one n
  have hmain := mainCost_nn n q
  have hc : 0 ≤ c := by unfold c; positivity
  have hlin : ∀ j ∈ Icc 1 (P₀ n), ∀ b ≤ B, ∀ x ≤ X,
      |lin x (residue n q) (proj n b j)| ≤ M j := by
    intro j hj b hb x hx
    exact (proj_AP hK hn hq hqn (hx.trans hX) (mem_Icc.mp hj).1 b).trans
      (add_le_add le_rfl (Nat.cast_le.mpr hb))
  have hb1 : (B : ℝ) ≤ (U n : ℝ) * B :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast U_one hn)
  have hM1 : M 1 ≤ c + (U n : ℝ) * B := by
    simpa [M] using add_le_add (le_refl c) hb1
  have hsum : ∑ j ∈ Icc 1 (P₀ n), M j ≤ T n * (c + (U n : ℝ) * B) := by
    refine (ap_sum_bound hn hc B).trans ?_
    rw [mul_add,mul_comm c]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hT)
  have hcap : c + (U n : ℝ) * B ≤ 2 * K * T n ^ 3 * apCost n B q := by
    have hcost : mainCost n q + (U n : ℝ) * B ≤ apCost n B q := by
      rw [apCost_eq,extra]
      exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))
    have hm : 1 ≤ 2 * K * T n ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hK1)
        (one_le_pow₀ hT)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 2 * K * T n ^ 3))
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hm)
  rw [← lin_AP]
  refine (lin_R_est hn hB hX (residue n q) M hlin).trans ?_
  calc
    _ ≤ 6 * T n ^ 2 * (c + (U n : ℝ) * B) + T n * (T n * (c + (U n : ℝ) * B)) := add_le_add
        (mul_le_mul_of_nonneg_left hM1 (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 7 * T n ^ 2 * (c + (U n : ℝ) * B) := by ring
    _ ≤ 7 * T n ^ 2 * (2 * K * T n ^ 3 * apCost n B q) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = 14 * K * T n ^ 5 * apCost n B q := by ring
    _ ≤ _ := by
      have ha := apCost_nn n B q
      gcongr
      norm_num

end B12P.Core
