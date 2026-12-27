import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

noncomputable section
namespace TriangleRv03
open Finset

theorem cap_L {H h L : ℝ} (hH : 100 ≤ H) (h₁ : H ≤ h) (h₂ : h ≤ H+1)
    (ha : ∀ m : ℕ, 2 ≤ m →
      L - 2*h ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
        (2*((m:ℝ)-1)*h + (m:ℝ)/2)) :
    L ≤ 20 * H^2 := by
  by_contra! hL
  have hpos : 0 < 2*h+1/2 := by linarith
  have hl : 0 < L := by nlinarith [sq_nonneg H]
  let m := ⌈L/(2*h+1/2)⌉₊
  have htop : L ≤ (m:ℝ)*(2*h+1/2) := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hbottom : ((m:ℝ)-1)*(2*h+1/2) < L := by
    rw [← lt_div_iff₀ hpos]
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_pos hl hpos).le)
  have hm : 4*h+1 ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_right _ hpos
    apply le_trans _ htop
    have hsq := pow_le_pow_left₀ (show 0 ≤ h by linarith) h₂ 2
    nlinarith [mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ H-100 by linarith)]
  have hm₂ : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have hp : 0 ≤ 2*(m:ℝ)*Real.log 16 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  exact ha m hm₂ ⟨by linarith, by linarith⟩

namespace Tail
open Filter
open scoped Topology

private def weight (p : ℕ) := (p:ℝ) ^ (-(17/16):ℝ)
private def total : ℝ := ∑' p : ℕ, weight p

private lemma weight_sum (s : Finset ℕ) : ∑ p ∈ s, weight p ≤ total := by
  have hs : Summable weight := Real.summable_nat_rpow.mpr (by norm_num)
  exact hs.sum_le_tsum s (fun p _ => Real.rpow_nonneg (by positivity) _)

private lemma rate (B : ℝ) :
    Tendsto (fun K : ℕ => B * (Real.log K ^ 16 / (K:ℝ) ^ (1/48:ℝ))) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((16:ℕ):ℝ)
    (by norm_num : 0 < (1/48:ℝ))).tendsto_div_nhds_zero
  have h := (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
  simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using h

private lemma point {K p : ℝ} (hk : 0 < K) (hp : 1 ≤ p)
    (hl : p^2 ≤ K) (hu : K ≤ p^3) :
    1 + K * p ^ (-(9/8):ℝ) ≤ 2*K*K^(-(1/48):ℝ)*p^(-(17/16):ℝ) := by
  have hp' := zero_lt_one.trans_le hp
  have he : p ^ (9/8:ℝ) ≤ K := by
    apply le_trans _ hl
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hone : 1 ≤ K * p ^ (-(9/8):ℝ) := by
    rw [Real.rpow_neg hp'.le, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr he
  have hs : p ^ (-(9/8):ℝ) ≤ K ^ (-(1/48):ℝ) * p ^ (-(17/16):ℝ) := by
    have hz := Real.rpow_le_rpow_of_nonpos hk hu (by norm_num : -(1/48:ℝ) ≤ 0)
    rw [← Real.rpow_natCast_mul hp'.le 3 (-(1/48):ℝ)] at hz
    apply le_trans _ (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ p ^ (-(17/16):ℝ)))
    rw [← Real.rpow_add hp']
    norm_num
  linarith only [hone, mul_le_mul_of_nonneg_left hs hk.le]

private lemma sum_bound {C : ℝ} {K : ℕ} (hc : 0 ≤ C) (hk : 0 < (K:ℝ))
    (s : Finset ℕ) (hs : ∀ p ∈ s, p^2 ≤ K ∧ K < p^3) :
    (∑ p ∈ s, C * Real.log K ^ 16 * (1 + K * (p:ℝ) ^ (-(9/8):ℝ))) ≤
      (2*C*total * (Real.log K ^ 16 / (K:ℝ) ^ (1/48:ℝ))) * K := by
  let a := C * Real.log K ^ 16 * (2*K*(K:ℝ)^(-(1/48):ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  calc
    _ ≤ ∑ p ∈ s, a * weight p := by
      refine sum_le_sum fun p hps => ?_
      obtain ⟨hl,hu⟩ := hs p hps
      have hp : 1 ≤ p := by
        by_contra! h
        have : p = 0 := by omega
        simp [this] at hu
      have hs' := point hk (show (1:ℝ) ≤ p by exact_mod_cast hp)
        (by exact_mod_cast hl) (by exact_mod_cast hu.le)
      unfold a weight
      rw [mul_assoc (C * Real.log K ^ 16)]
      exact mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = a * (∑ p ∈ s, weight p) := (mul_sum _ _ _).symm
    _ ≤ a * total := mul_le_mul_of_nonneg_left (weight_sum s) ha
    _ = _ := by unfold a; rw [Real.rpow_neg hk.le]; ring

end Tail

open Filter in
theorem tail (C ε : ℝ) (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (K : ℕ) (E h : ℝ), N ≤ K → 4*K ≤ E → Real.log K ≤ h →
    ∀ s : Finset ℕ, (∀ p ∈ s, p^2 ≤ K ∧ K < p^3) →
    (∑ p ∈ s, C * Real.log K ^ 16 * (1 + K * (p:ℝ) ^ (-(9/8):ℝ))) ≤
        ε * (E*h/Real.pi) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr := (Tail.rate (2*C*Tail.total)).eventually (gt_mem_nhds he)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.and
    ((hlog.eventually (eventually_ge_atTop 1)).and (eventually_gt_atTop (0:ℕ))))
  refine ⟨N, ?_⟩
  intro K E h hK hE hh s hs
  obtain ⟨hrate,hlogK,hpos⟩ := hN K hK
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr hpos
  have hh' : 1 ≤ h := le_trans hlogK hh
  have he' : 0 ≤ E := by linarith
  apply (Tail.sum_bound hc hk s hs).trans
  apply (mul_le_mul_of_nonneg_right (le_of_lt hrate) hk.le).trans
  apply mul_le_mul_of_nonneg_left _ he.le
  rw [le_div_iff₀ Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left Real.pi_lt_four.le hk.le).trans
    ((mul_comm _ _).le.trans (hE.trans (le_mul_of_one_le_right he' hh')))

end TriangleRv03
end
