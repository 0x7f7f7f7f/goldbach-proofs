import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesRecurrence

/-! Certified two-factor contribution using a degree-six polynomial majorant. -/
namespace AdjacentPair.Shares
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

def part (d : ℕ) : ℝ :=
  ∫ z in domain (1/9) d, |(fiveMarks + 1) (d+1) (complete z)| / ∏ i, complete z i

namespace PairCost

def approx (a b x : ℝ) : ℝ :=
  let y := 1-2*x
  4 * (a*x+b) * (1+y^2+y^4+11/10*y^6)

def primitive (a b x : ℝ) : ℝ :=
  let y := 1-2*x
  a * (y^2/2+y^4/4+y^6/6+11*y^8/80) -
    (a+2*b) * (y+y^3/3+y^5/5+11*y^7/70)

theorem deriv (a b x : ℝ) : HasDerivAt (primitive a b) (approx a b x) x := by
  have h := (hasDerivAt_id' x).const_mul (2:ℝ) |>.const_sub 1
  have hp := ((((h.pow 2).div_const 2).add ((h.pow 4).div_const 4)).add
    ((h.pow 6).div_const 6)).add (((h.pow 8).const_mul 11).div_const 80)
  have hq := ((h.add ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)).add
    (((h.pow 7).const_mul 11).div_const 70)
  convert (hp.const_mul a).sub (hq.const_mul (a+2*b)) using 1
  · funext t
    simp [primitive]
  · unfold approx
    ring

theorem upper {x a b : ℝ} (hl : 37 / 100 ≤ x) (hu : x ≤ 1 / 2) (hn : 0 ≤ a*x+b) :
    |a*x+b| / (x * (1-x)) ≤ approx a b x := by
  have hp : 0 < x * (1-x) := mul_pos (by linarith) (by linarith)
  have hsq : 11 * (1-2*x)^2 ≤ 1 := by nlinarith
  rw [abs_of_nonneg hn, div_le_iff₀ hp]
  suffices h : 0 ≤ approx a b x * (x * (1-x)) - (a*x+b) from sub_nonneg.mp h
  have he : approx a b x * (x * (1-x)) - (a*x+b) =
      (a*x+b) * (1-2*x)^6 * (1 - 11 * (1-2*x)^2) / 10 := by
    unfold approx
    ring
  rw [he]
  exact div_nonneg (mul_nonneg (mul_nonneg hn (by positivity)) (sub_nonneg.mpr hsq))
    (by norm_num)

def piece (a b l u : ℝ) : ℝ → ℝ := (Set.Ico l u).indicator (approx a b)

theorem cont (a b : ℝ) : Continuous (approx a b) := by
  unfold approx
  fun_prop

theorem integrable (a b l u : ℝ) : Integrable (piece a b l u) := by
  exact (integrable_indicator_iff measurableSet_Ico).mpr
    (((cont a b).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self)

theorem piece_integral (a b : ℝ) {l u : ℝ} (hle : l ≤ u) :
    (∫ x, piece a b l u x) = primitive a b u - primitive a b l := by
  rw [piece, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv a b x)
    ((cont a b).intervalIntegrable _ _)

def line : ℝ → ℝ :=
  piece 13 (-21/5) (37/100) (2/5) +
  piece (7/2) (-2/5) (2/5) (9/20) +
  piece (3/2) (1/2) (9/20) (1/2)

theorem line_integrable : Integrable line :=
  ((integrable _ _ _ _).add (integrable _ _ _ _)).add (integrable _ _ _ _)

theorem line_integral : (∫ x, line x) ≤ 567839/1000000 := by
  unfold line
  rw [integral_add' ((integrable _ _ _ _).add (integrable _ _ _ _)) (integrable _ _ _ _),
    integral_add' (integrable _ _ _ _) (integrable _ _ _ _),
    piece_integral _ _ (by norm_num), piece_integral _ _ (by norm_num),
    piece_integral _ _ (by norm_num)]
  norm_num [primitive]

theorem line_outside {x : ℝ} (h : x ∉ Set.Ioo (1/9:ℝ) (1/2)) : line x = 0 := by
  have h₁ : x ∉ Set.Ico (37/100:ℝ) (2/5) := by
    rintro ⟨h₁,h₂⟩; exact h ⟨by linarith,by linarith⟩
  have h₂ : x ∉ Set.Ico (2/5:ℝ) (9/20) := by
    rintro ⟨h₁,h₂⟩; exact h ⟨by linarith,by linarith⟩
  have h₃ : x ∉ Set.Ico (9/20:ℝ) (1/2) := by
    rintro ⟨h₁,h₂⟩; exact h ⟨by linarith,h₂⟩
  simp only [line, Pi.add_apply, piece, Set.indicator_of_notMem h₁,
    Set.indicator_of_notMem h₂, Set.indicator_of_notMem h₃, add_zero]

theorem line_le {x : ℝ} (h : x < 1/2) : |pair x| / (x * (1-x)) ≤ line x := by
  by_cases hx : x < 37/100
  · have hy : x < 2/5 := by linarith
    have hz : x < 9/20 := by linarith
    have hp : pair x = 0 := by
      simp [pair,not_le.mpr hx,max_eq_right (sub_nonpos.mpr hy.le),
        max_eq_right (sub_nonpos.mpr hz.le)]
    simp [hp,line,piece,Set.indicator,hx.not_ge,hy.not_ge,hz.not_ge]
  have h₁ := le_of_not_gt hx
  by_cases hy : x < 2/5
  · have hz : x < 9/20 := by linarith
    have hp : pair x = 13*x + (-21/5) := by
      simp [pair,h₁,max_eq_right (sub_nonpos.mpr hy.le),
        max_eq_right (sub_nonpos.mpr hz.le)]
      ring
    simp [hp,line,piece,Set.indicator,h₁,hy,hy.not_ge,hz.not_ge]
    apply upper h₁ h.le
    linarith
  have h₂ := le_of_not_gt hy
  by_cases hz : x < 9/20
  · have hp : pair x = 7/2*x + (-2/5) := by
      simp [pair,h₁,max_eq_left (sub_nonneg.mpr h₂),
        max_eq_right (sub_nonpos.mpr hz.le)]
      ring
    simp [hp,line,piece,Set.indicator,h₂,hy,hz,hz.not_ge]
    apply upper h₁ h.le
    linarith
  have h₃ := le_of_not_gt hz
  have hp : pair x = 3/2*x + 1/2 := by
    simp [pair,h₁,max_eq_left (sub_nonneg.mpr h₂),
      max_eq_left (sub_nonneg.mpr h₃)]
    ring
  simp only [one_div] at h
  simp [hp,line,piece,Set.indicator,hy,hz,h₃,h]
  apply upper h₁ (by simpa only [one_div] using h.le)
  linarith

theorem scalar_integral :
    (∫ t in Set.Ioo (1/9:ℝ) (1/2), |pair t| / (t * (1-t))) ≤ 567839/1000000 := by
  rw [← integral_indicator measurableSet_Ioo]
  refine le_trans (integral_mono_of_nonneg ?_ line_integrable ?_) line_integral
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Set.Ioo (1/9:ℝ) (1/2)
    · rw [Set.indicator_of_mem hx]
      exact div_nonneg (abs_nonneg _) (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))
    · rw [Set.indicator_of_notMem hx]
      exact le_rfl
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Set.Ioo (1/9:ℝ) (1/2)
    · rw [Set.indicator_of_mem hx]
      exact line_le hx.2
    · rw [Set.indicator_of_notMem hx, line_outside hx]

theorem domain_eq : domain (1/9) 1 =
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (1/9:ℝ) (1/2) := by
  ext z
  have he : complete z 0 = z 0 := by simp [complete]
  have he' : complete z 1 = 1 - z 0 := by
    change complete z (Fin.last 1) = _
    rw [complete,Fin.snoc_last,Fin.sum_univ_one]
  change _ ↔ 1/9 < z 0 ∧ z 0 < 1/2
  constructor
  · intro h
    have h₁ := h.1 (show (0:Fin 2) < 1 by decide)
    exact ⟨(h.2 0).trans_eq he,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      linarith
    · intro i
      fin_cases i <;> simp <;> linarith

end PairCost

theorem part_one : part 1 ≤ 567839/1000000 := by
  have h := PairCost.scalar_integral
  rw [← (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _), ← PairCost.domain_eq] at h
  refine le_trans (le_of_eq (setIntegral_congr_fun (measurableSet_domain _ _) ?_)) h
  intro z hz
  change |(fiveMarks + 1) 2 (complete z)| / (∏ i, complete z i) = |pair (z 0)| / (z 0 * (1-z 0))
  rw [pair_score hz, Fin.prod_univ_castSucc, Fin.prod_univ_one, complete,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_one]

theorem witness_of_remaining (h : ∑ d ∈ Icc 2 7, part d < 432161/1000000) : Witness := by
  apply witness_of_fiveMarks
  change ∑ d ∈ Icc 1 7, part d < 1
  rw [show (Icc 1 7 : Finset ℕ) = insert 1 (Icc 2 7) by decide, sum_insert (by decide)]
  linarith [part_one]

end
end AdjacentPair.Shares
