import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02DivisorSums
import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02CoprimeCount

/-! 计算与步长互素的模数保留下来的分圆次数。 -/

open Finset Real
namespace DM02

def coprimeRank (D M : ℕ) : ℕ := ∑ q ∈ coprimeSet M D, q.totient

variable {D M : ℕ}

private theorem mass_upper (D M : ℕ) :
    (∑ n ∈ coprimeSet M D, n) ≤ D * (coprimeSet M (D/16)).card + 16*coprimeRank D M := by
  have hh : (∑ n ∈ coprimeSet M D, n) =
      ∑ a ∈ Icc 1 D, ∑ j ∈ Icc 1 (D/a),
        if M.Coprime (a*j) then a.totient else 0 := by
    rw [← sum_divisor_interval D (fun a n => if M.Coprime n then a.totient else 0),
      coprimeSet,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split <;> simp_all [Nat.sum_totient]
  have hs : D * (coprimeSet M (D/16)).card =
      ∑ a ∈ Icc 1 D, if a ∈ coprimeSet M (D/16) then D else 0 := by
    have hsub : coprimeSet M (D/16) ⊆ Icc 1 D :=
      (filter_subset _ _).trans (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
    rw [← sum_filter,filter_mem_eq_of_subset hsub,sum_const,smul_eq_mul,mul_comm]
  have hr : coprimeRank D M = ∑ a ∈ Icc 1 D, if M.Coprime a then a.totient else 0 := by
    rw [coprimeRank,coprimeSet,sum_filter]
  rw [hh,hs,hr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  have huv : (∑ j ∈ Icc 1 (D/a), if M.Coprime (a*j) then a.totient else 0)
      ≤ D/a * a.totient := by
    apply le_trans (sum_le_card_nsmul _ _ a.totient (fun j _ => by split <;> omega))
    simp [smul_eq_mul]
  by_cases hc : M.Coprime a
  · rw [ite_eq_left hc]
    by_cases hu : a ≤ D/16
    · have hm : a ∈ coprimeSet M (D/16) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ha).1,hu⟩,hc⟩
      rw [ite_eq_left hm]
      have h1 := Nat.mul_le_mul_left (D/a) (Nat.totient_le a)
      exact huv.trans ((h1.trans (Nat.div_mul_le_self D a)).trans (Nat.le_add_right _ _))
    · have h : D/a ≤ 16 := le_of_lt
        ((Nat.div_lt_iff_lt_mul (show 0 < a from (mem_Icc.mp ha).1)).mpr
          (show D < 16*a by omega))
      exact huv.trans ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _))
  · have h (j : ℕ) : ¬M.Coprime (a*j) := fun e => hc (e.of_dvd_right (dvd_mul_right _ _))
    simp [h]

private theorem mass_lower (D M : ℕ) :
    D * (coprimeSet M D).card ≤ 2*(∑ n ∈ coprimeSet M D, n) +
      D * (coprimeSet M (D/2)).card := by
  have hsub : coprimeSet M (D/2) ⊆ coprimeSet M D :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
  have hu : D * (coprimeSet M D \ coprimeSet M (D/2)).card ≤
      2 * (∑ n ∈ coprimeSet M D, n) := by
    let S := coprimeSet M D \ coprimeSet M (D/2)
    calc
      _ = ∑ _ ∈ S, D := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ n ∈ S, 2*n := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn,ht⟩ := mem_sdiff.mp hn
        obtain ⟨hn,hc⟩ := mem_filter.mp hn
        have h : ¬ n ≤ D/2 := fun e => ht (mem_filter.mpr ⟨mem_Icc.mpr
          ⟨(mem_Icc.mp hn).1,e⟩,hc⟩)
        omega
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset)
  rw [← card_sdiff_add_card_eq_card hsub,mul_add]
  exact Nat.add_le_add_right hu _

theorem coprime_mass_finite (hm : 0 < M)
    (he : 32 * (2:ℝ)^M.primeFactors.card ≤ D * proportion M) :
    (D:ℝ)^2 * proportion M ≤ 128 * coprimeRank D M := by
  have h : D * (coprimeSet M D).card ≤
      2*(D * (coprimeSet M (D/16)).card + 16*coprimeRank D M) +
      D * (coprimeSet M (D/2)).card :=
    (mass_lower D M).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (mass_upper D M)) _)
  have h' : (D:ℝ)*(coprimeSet M D).card ≤ 2*(D*(coprimeSet M (D/16)).card +
      16*(coprimeRank D M:ℝ)) + D*(coprimeSet M (D/2)).card := by exact_mod_cast h
  have hf : 0 ≤ proportion M := by unfold proportion; positivity
  have hi (k : ℕ) : ((coprimeSet M (D/k)).card:ℝ) ≤
      (D:ℝ)/k * proportion M + 2^M.primeFactors.card := by
    have h1 := (abs_le.mp (coprime_estimate hm (D/k))).2
    have h2 := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=D) (n:=k)) hf
    linarith
  have h2 := mul_le_mul_of_nonneg_left (hi 2) (Nat.cast_nonneg (α:=ℝ) D)
  have h16 := mul_le_mul_of_nonneg_left (hi 16) (Nat.cast_nonneg (α:=ℝ) D)
  have hD := mul_le_mul_of_nonneg_left (abs_le.mp (coprime_estimate hm D)).1
    (Nat.cast_nonneg (α:=ℝ) D)
  push_cast at h2 h16
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) D)]

end DM02
