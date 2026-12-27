import Conjectures.TriangleLogSaving.Zc02.Diagonal
import Conjectures.TriangleLogSaving.Zc02.Singular
import Conjectures.TriangleLogSaving.Zc02.Inside

/- Adapts lingfengalg's Pc04.MontgomeryUpper, verified commit 5b1d2341db.
   The new estimates retain both leading constants in the pair sum. -/
open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Topology ArithmeticFunction.vonMangoldt

noncomputable section
namespace ZDen

private theorem rates {L T : ℝ} (hL : 0 ≤ L) (hT : 2 ≤ T)
    (hr : 100*L ≤ 99*Real.log T) :
    Real.exp L ≤ T ∧ Real.exp L * (L+1) ≤ 100*T ∧ (Real.log (T+3))^2 ≤ 10*T := by
  have ht : 0 < T := by linarith
  have he : Real.exp L ≤ T := (Real.exp_le_exp.mpr (by linarith : L ≤ Real.log T)).trans_eq
    (Real.exp_log ht)
  refine ⟨he, ?_, ?_⟩
  · have h := Real.add_one_le_exp (Real.log T - L)
    rw [Real.exp_sub, Real.exp_log ht, le_div_iff₀ (Real.exp_pos _)] at h
    linarith only [h, mul_le_mul_of_nonneg_right
      (show L+1 ≤ 100*(Real.log T - L+1) by linarith) (Real.exp_pos L).le]
  · have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < T+3 by linarith))
    rw [Real.log_sqrt (by linarith)] at h
    have h' := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ T+3))
      (show Real.log (T+3) ≤ 2 * Real.sqrt (T+3) by linarith) 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h'
    linarith

private theorem packed {p C L T : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (hT : 2 ≤ T)
    (he : Real.exp L * (L+1) ≤ 100*T)
    (hp : p ≤ T * (54/100 * L + C) + C * Real.exp L * (L + 1)) :
    primeWeight L * p ≤ T * (55/100 * L + (108 + 202*101*C)) := by
  have ht : 0 < T := by linarith
  have ha : 0 ≤ primeWeight L := by unfold primeWeight; positivity
  have hb : primeWeight L ≤ 202 := by
    unfold primeWeight
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2*L ≤ 0)]
  have hx : L ≤ Real.exp (2*L) := by linarith [Real.add_one_le_exp (2*L)]
  have hy : L * Real.exp (-2*L) ≤ 1 := by
    rw [show -2*L = -(2*L) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hx (Real.exp_pos _).le
  have hz : primeWeight L*(54/100*L) ≤ 55/100*L + 108 := by
    unfold primeWeight
    linarith only [hy,hL]
  refine (mul_le_mul_of_nonneg_left hp ha).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hz ht.le,
    mul_le_mul_of_nonneg_left he (mul_nonneg ha hC.le),
    mul_le_mul_of_nonneg_right hb (mul_pos ht hC).le]

theorem sharp (hRH : RiemannHypothesis) :
    ∀ Z : ZetaZeroEnumeration, ∃ C : ℝ, 0 < C ∧ ∀ (L T : ℝ), 0 ≤ L → 2 ≤ T →
      100*L ≤ 99*Real.log T → Real.pi * F2 Z T L ≤
      T * ((101/100*Real.exp (-4*L) + 1/100*Real.exp (-2*L))*(Real.log T)^2 + 55/100*L + C) := by
  intro Z
  obtain ⟨Cp,hCp,hP⟩ := primeBound diagonal
  obtain ⟨D,hD,hpt⟩ := singular hRH
  obtain ⟨Cout, _, hOut⟩ := out_cauchy_pointwise Z hRH
  obtain ⟨Cin, _, hIn⟩ := in_cauchy_outside_pointwise Z hRH
  let C := 108 + 202*101*Cp +
    1000 * (24^2 * Real.pi + D^2 + 90 * Cout^2) + 20 * Cin^2
  refine ⟨C, by unfold C; positivity, fun L T hL hT hr => ?_⟩
  have ht : 0 < T := by linarith
  obtain ⟨he, he',hl⟩ := rates hL hT hr
  obtain ⟨hi, hp⟩ := hP L T hL ht
  have hb := inside Z hT hi (hpt Z Cout hOut hL hT)
  have hw := packed hCp hL hT he' hp
  have hS_int_all := (energy Z L T).1
  obtain ⟨hIn_neg, hIn_pos⟩ := hIn T hT
  have hOut_bound := exterior Z (L := L) hIn_neg hIn_pos
  have hcompl : (Icc (0 : ℝ) T)ᶜ = Iio (0 : ℝ) ∪ Ioi T := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases h0 : s < 0
      · exact Or.inl h0
      · push Not at h0
        exact Or.inr (lt_of_not_ge fun hle => h ⟨h0, hle⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi T) := Set.disjoint_left.mpr fun s h1 h2 => by
    have : s < 0 := h1
    have : T < s := h2
    linarith
  have htotal : Real.pi * F2 Z T L =
      (∫ s in Icc (0 : ℝ) T, ‖S_in Z L T s‖ ^ 2) +
      ((∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2) +
       (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2)) := by
    rw [← (energy Z L T).2, ← integral_add_compl measurableSet_Icc hS_int_all,
        hcompl, setIntegral_union hdisj measurableSet_Ioi
          hS_int_all.integrableOn hS_int_all.integrableOn]

  rw [htotal]
  refine (add_le_add hb hOut_bound).trans ?_
  change _ ≤ T * (zeroWeight L * (Real.log T)^2 + 55/100 * L + C)
  unfold C
  linarith only [hw, mul_le_mul_of_nonneg_left he Real.pi_pos.le,
    mul_le_mul_of_nonneg_left hl (sq_nonneg Cin), mul_le_mul_of_nonneg_left hl (sq_nonneg Cout)]

end ZDen
