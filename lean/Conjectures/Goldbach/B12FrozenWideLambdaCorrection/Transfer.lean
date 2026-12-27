import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.First
import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Principal

open Finset MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
namespace FWL

def OnArcs (n : ℕ) : Prop := ∀ F : ℝ → ℂ, Continuous F → Function.Periodic F 1 →
     (∫ t in (0:ℝ)..1, (W n).indicator F t) =
     ∑ q ∈ Icc 1 (Q n), ∑ r ∈ units q,
       ∫ β in -(width n q)..width n q, F ((r : ℝ) / q + β)

def Transfer (n : ℕ) : Prop := ∀ w : ℝ, 0 ≤ w → w ≤ 1 / 2 →
    ∀ (g : ℕ → ℂ) (T : ℝ), 0 ≤ T →
     (∀ x ≤ n, ‖∑ m ∈ Icc 1 x, g m‖ ≤ T) →
     ‖∫ β in -w..w, V n β * (∑ m ∈ Icc 1 n, g m * E ((m : ℝ) * β)) *
       E (-(n : ℝ) * β)‖ ≤ L n * T

def X (n : ℕ) := S n (f n (U n) (B n))
def Y (n : ℕ) := S n (f n (B n) (Q n))
def osc (n : ℕ) (t : ℝ) := E (-(n : ℝ) * t)
def mainFn (n : ℕ) (t : ℝ) : ℂ := X n t * Y n t * osc n t

theorem main_cont (n : ℕ) : Continuous (mainFn n) :=
  ((s_cont _ _).mul (s_cont _ _)).mul (fw_cont.comp (continuous_const.mul continuous_id))

theorem main_periodic (n : ℕ) : Function.Periodic (mainFn n) 1 := by
  intro t
  unfold mainFn X Y osc
  rw [s_per, s_per n (f n (B n) (Q n)),mul_add,mul_one,fw_add,←fw_conj,fw_nat,map_one,mul_one]

def maj (n q r : ℕ) (t : ℝ) : ℂ :=
  D n (U n) (B n) q * V n t * Y n ((r:ℝ)/q + t) * osc n ((r:ℝ)/q + t)

theorem maj_cont (n q r : ℕ) : Continuous (maj n q r) := by
  have hs : Continuous (fun t : ℝ => (r:ℝ)/q + t) := continuous_const.add continuous_id
  exact ((continuous_const.mul (v_cont _)).mul ((s_cont _ _).comp hs)).mul
    (fw_cont.comp (continuous_const.mul hs))

theorem maj_sum (n q : ℕ) (t : ℝ) :
    ∑ r ∈ units q, maj n q r t =
      V n t * (∑ m ∈ Icc 1 n, princ n q m * E ((m:ℝ)*t)) * osc n t := by
  have he (r : ℕ) : osc n ((r:ℝ)/q + t) = conj (Z q n r) * osc n t := by
    rw [osc, mul_add,fw_add,osc,Z,fw_conj,neg_mul]
  simp only [maj,Y,he,s_eq,princ,R,mul_add,fw_add,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
  unfold Z; ring

theorem maj_q {n q : ℕ} (h : Good n) (hq : 0 < q) (hqQ : q ≤ Q n)
    (hAP : AP n q) (hr : RamB q) (hd : Dens n q) (hk : Transfer n) :
    ‖∑ r ∈ units q, ∫ β in -(width n q)..width n q, maj n q r β‖ ≤
      L n ^ 14 * (target n q / q) := by
  have hi (r : ℕ) (_ : r ∈ units q) :
      IntervalIntegrable (maj n q r) volume (-(width n q)) (width n q) :=
    (maj_cont n q r).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum hi]
  simp only [maj_sum]
  have ht := target_nn h q
  have hT := h.nonneg
  exact (hk (width n q) (width_nonneg _ _) (width_small h hq) (princ n q)
    (L n ^ 13 * (target n q / q)) (by positivity)
    (fun _ hx => principal_prefix h hq hqQ hAP hr hd hx)).trans (le_of_eq (by ring))

theorem maj_all {n : ℕ} (h : Good n)
    (hAP : ∀ q ∈ Icc 1 (Q n), AP n q)
    (hr : ∀ q ∈ Icc 1 (Q n), RamB q)
    (hd : ∀ q ∈ Icc 1 (Q n), Dens n q)
    (hk : Transfer n) :
    ‖∑ q ∈ Icc 1 (Q n), ∑ r ∈ units q, ∫ β in -(width n q)..width n q, maj n q r β‖ ≤
      L n ^ 17 * ((n:ℝ) / M n) := by
  have hT := h.nonneg
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun q hq =>
    maj_q h (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 (hAP q hq) (hr q hq) (hd q hq) hk)).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_target h) (by positivity : 0 ≤ L n ^ 14)).trans
    (le_of_eq (by ring))

theorem measurable_W (n : ℕ) : MeasurableSet (W n) := by
  unfold W
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => ?_
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun r => ?_
  simp only [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ ?_)))
  · by_cases h : 1 ≤ q <;> simp [h]
  · by_cases h : q ≤ Q n <;> simp [h]
  · by_cases h : r ≤ q <;> simp [h]
  · by_cases h : r.Coprime q <;> simp [h]
  · exact measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const

theorem y_energy {n : ℕ} (ha : OnArcs n)
    (hy : (∫ t in (0:ℝ)..1, ‖Y n t‖ ^ 2) ≤ (n:ℝ) * L n ^ 7) :
    (∑ q ∈ Icc 1 (Q n), ∑ r ∈ units q,
       ∫ t in -(width n q)..width n q, ‖Y n ((r:ℝ)/q + t)‖ ^ 2) ≤ (n:ℝ) * L n ^ 7 := by
  let f := fun t : ℝ => ‖Y n t‖ ^ 2
  have hc : Continuous f := (s_cont n (FWL.f n (B n) (Q n))).norm.pow 2
  have hp : Function.Periodic (fun t => (f t:ℂ)) 1 := by
    intro t; dsimp only [f,Y]; rw [s_per]
  have he := ha (fun t => (f t:ℂ)) (Complex.continuous_ofReal.comp hc) hp
  have he' : (∫ t in (0:ℝ)..1, (W n).indicator f t) =
      ∑ q ∈ Icc 1 (Q n), ∑ r ∈ units q,
       ∫ t in -(width n q)..width n q, f ((r:ℝ)/q + t) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
    refine Eq.trans ?_ he
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ W n <;> simp [ht]
  rw [← he']
  have hi : IntervalIntegrable f volume 0 1 := hc.intervalIntegrable _ _
  have hi' : IntervalIntegrable ((W n).indicator f) volume 0 1 :=
    ⟨hi.1.indicator (measurable_W n), hi.2.indicator (measurable_W n)⟩
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one hi' hi ?_) hy
  intro t _
  by_cases ht : t ∈ W n
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]; exact sq_nonneg _

end FWL
