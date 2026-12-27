import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Defs

noncomputable section
namespace B12P
open Finset

namespace Gcd

theorem mu_bound (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

theorem reduced {q : ℕ} (hq : 0 < q) (d j : ℕ) :
    Nat.gcd (d * j) q = Nat.gcd j q * Nat.gcd d (q / Nat.gcd j q) := by
  have hj := Nat.gcd_pos_of_pos_right j hq
  have hc := Nat.coprime_div_gcd_div_gcd hj
  rw [← hc.gcd_mul_right_cancel d, ← Nat.gcd_mul_left, mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left j q), Nat.mul_div_cancel' (Nat.gcd_dvd_right j q)]

theorem sum_dilated {r t : ℕ} (ht : 0 < t) (hd : t ∣ r) (X : ℕ) :
    (∑ d ∈ (Icc 1 X).filter (fun d => Nat.gcd d r = t), mu d / (d : ℝ)) =
      mu t / (t : ℝ) * schN r (X / t) := by
  let A := (Icc 1 (X / t)).filter (fun u => Nat.Coprime u r)
  have hsub : A.image (t * ·) ⊆ (Icc 1 X).filter (fun d => Nat.gcd d r = t) := by
    intro d hd'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd'
    obtain ⟨hui,huc⟩ := mem_filter.mp hu
    obtain ⟨hu1,hu2⟩ := mem_Icc.mp hui
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ht hu1, ?_⟩,?_⟩
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le ht).mp hu2
    · have huc' := huc.of_dvd_right (Nat.div_dvd_of_dvd hd)
      calc
        Nat.gcd (t * u) r = Nat.gcd (t * u) (t * (r / t)) := by rw [Nat.mul_div_cancel' hd]
        _ = t := by rw [Nat.gcd_mul_left, huc'.gcd_eq_one, mul_one]
  have hzero : ∀ d ∈ (Icc 1 X).filter (fun d => Nat.gcd d r = t),
      d ∉ A.image (t * ·) → mu d / (d : ℝ) = 0 := by
    intro d hdi hout
    obtain ⟨hdi,hdg⟩ := mem_filter.mp hdi
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hdi
    have htd : t ∣ d := hdg ▸ Nat.gcd_dvd_left d r
    have htr : t * (d / t) = d := Nat.mul_div_cancel' htd
    by_cases h : ArithmeticFunction.moebius d = 0
    · simp [mu,h]
    exfalso
    apply hout
    refine mem_image.mpr ⟨d / t,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,htr⟩
    · exact Nat.div_pos (Nat.le_of_dvd hd1 htd) ht
    · exact Nat.div_le_div_right hd2
    · have hs : Squarefree (t * (d / t)) := by
        rw [htr]
        exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp h
      have hc : Nat.Coprime (d / t) (r / t) := by
        simpa only [hdg] using (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left r hd1))
      have hm := (Nat.coprime_of_squarefree_mul hs).symm.mul_right hc
      rwa [Nat.mul_div_cancel' hd] at hm
  rw [← sum_subset hsub hzero, sum_image (fun _ _ _ _ he => Nat.mul_left_cancel ht he)]
  unfold schN
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have htu := ((mem_filter.mp hu).2.of_dvd_right hd).symm
  unfold mu
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime htu, Int.cast_mul, Nat.cast_mul]
  ring

theorem scale {X t u : ℕ} (ht : 0 < t) (hu : u ≤ X) :
    ((u : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (t : ℝ) * (((X / t : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  have h : X < (X / t + 1) * t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have h1 : (u : ℝ) + 1 ≤ (t : ℝ) * (((X / t : ℕ) : ℝ) + 1) := by
    rw [mul_comm]
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt hu h)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le ht1 (by norm_num)) (by positivity)

theorem endpoint {K : ℝ} (hK : Harm K) {n q r t X : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hqr : r ∣ q) (ht : 0 < t) (hd : t ∣ r) (hX : U n ≤ X) :
    |∑ d ∈ (Icc 1 X).filter (fun d => Nat.gcd d r = t), mu d / (d : ℝ)| ≤
      K * tau q ^ 2 / S n := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.1
  have hrt : tau r ≤ tau q := by
    unfold tau
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hq.ne' hqr)
  have hr0 : 0 ≤ tau r := by unfold tau; positivity
  rw [sum_dilated ht hd X, abs_mul, abs_div, Nat.abs_cast]
  calc
    _ ≤ 1 / (t : ℝ) * (K * tau r ^ 2 / ((((X / t : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ))) :=
      mul_le_mul (div_le_div_of_nonneg_right (mu_bound t) (by positivity))
        (hK.2 r (X / t) hr) (abs_nonneg _) (by positivity)
    _ = K * tau r ^ 2 / ((t : ℝ) * ((((X / t : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ))) := by ring
    _ ≤ _ := by
      have hS : 0 < S n := by unfold S; positivity
      exact div_le_div₀ (by positivity) (by gcongr) hS (scale ht hX)

end Gcd

theorem gcd_harm {K : ℝ} (hK : Harm K) {n q : ℕ} (hq : 0 < q) (j g X : ℕ) :
    |∑ d ∈ (Ioc (U n) X).filter (fun d => Nat.gcd (d * j) q = g), mu d / (d : ℝ)| ≤
      2 * K * tau q ^ 2 / S n := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK.1
  by_cases hempty : ((Ioc (U n) X).filter (fun d => Nat.gcd (d * j) q = g)) = ∅
  · rw [hempty, sum_empty, abs_zero]
    unfold S
    positivity
  obtain ⟨d₀,hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨hd₀,hg⟩ := mem_filter.mp hd₀
  have hX := (mem_Ioc.mp hd₀).1.le.trans (mem_Ioc.mp hd₀).2
  let r := q / Nat.gcd j q
  let t := Nat.gcd d₀ r
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right j q))
    (Nat.gcd_pos_of_pos_right j hq)
  have hqr : r ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j q)
  have ht : 0 < t := Nat.gcd_pos_of_pos_right _ hr
  have hd : t ∣ r := Nat.gcd_dvd_right _ _
  have heq : (Ioc (U n) X).filter (fun d => Nat.gcd (d * j) q = g) =
      ((Icc 1 X).filter fun d => Nat.gcd d r = t) \
      ((Icc 1 (U n)).filter fun d => Nat.gcd d r = t) := by
    have hiff (d : ℕ) : Nat.gcd (d * j) q = g ↔ Nat.gcd d r = t := by
      rw [← hg, Gcd.reduced hq d, Gcd.reduced hq d₀]
      exact ⟨Nat.mul_left_cancel (Nat.gcd_pos_of_pos_right j hq), congrArg (Nat.gcd j q * ·)⟩
    ext d
    simp only [mem_filter,mem_Ioc,mem_sdiff,mem_Icc,hiff]
    omega
  have hsub : ((Icc 1 (U n)).filter fun d => Nat.gcd d r = t) ⊆
      ((Icc 1 X).filter fun d => Nat.gcd d r = t) :=
    Finset.filter_subset_filter _ (Icc_subset_Icc (le_refl _) hX)
  rw [heq,sum_sdiff_eq_sub hsub]
  refine (abs_sub _ _).trans ((add_le_add (Gcd.endpoint hK hq hr hqr ht hd hX)
    (Gcd.endpoint hK (n := n) hq hr hqr ht hd le_rfl)).trans ?_)
  exact le_of_eq (by ring)

end B12P
