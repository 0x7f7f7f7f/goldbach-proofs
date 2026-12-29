import Conjectures.TriangleLogSaving.Wp02.Slice
import Conjectures.TriangleLogSaving.Wp01
/- Uses WP01 and adapts the telescoping remainder and integral truncation
from WP03 One and Budget by allezgavin. -/
noncomputable section
namespace WLo
open Real MeasureTheory Filter
open scoped Classical

private def tailP (n : ℕ) := (2*(n:ℝ)^2+8*n+12)/Y n

private theorem residue_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (1+(j:ℝ))^2/Y j) + tailP n = 12 := by
  induction n with
  | zero => norm_num [tailP,Y]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    unfold tailP Y
    push_cast
    rw [pow_succ]
    field_simp
    ring

private theorem residue (j : ℕ) : (1+(j:ℝ))^2/Y j ≤ 12 := by
  refine (Finset.single_le_sum (f := fun i : ℕ => (1+(i:ℝ))^2/Y i)
    (fun i _ => by unfold Y; positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans ?_
  exact (le_add_of_nonneg_right (show 0 ≤ tailP (j+1) by unfold tailP Y; positivity)).trans
    (residue_sum _).le

private theorem weight_eq (X y z : ℝ) :
    ZUpper.weight X y z = (mult y : ℝ) * mult z * (4/(4+(y-z)^2)) * cos (log X*(y-z)) := by
  unfold ZUpper.weight
  rw [Nat.cast_mul, mul_comm (y-z) (log X), mul_div_assoc]
  rfl

private theorem full_eq {Γ : Finset ℝ} {T : ℝ} (hg : complete Γ T) :
    ZUpper.full (Set.Ioc 0 T) Γ := by
  intro y
  exact (hg y).trans and_assoc.symm

private theorem sum_eq (Γ : Finset ℝ) (X : ℝ) :
    (∑ y ∈ Γ, ∑ z ∈ Γ, ZUpper.weight X y z) = F Γ (log X) := by
  simp only [weight_eq, F]

private theorem identify {X : ℝ} {j : ℕ} {Γ : Finset ℝ} (hg : complete Γ (Y j)) :
    P X j = F Γ (log X) / Y j :=
  congrArg (fun r : ℝ => r / Y j) ((ZUpper.F_eq X (Y j) Γ (full_eq hg)).trans (sum_eq Γ X))

private theorem truncate {X : ℝ} (hx : 0 < X) {j : ℕ} (hg : Integrable (G X j)) :
    ∀ᶠ M : ℕ in atTop, Y j * (∫ t in Set.Ioi (0:ℝ), G X j t) ≤
      2 * (∑ m ∈ Finset.range M, weight X m * (Y j * band j m)) + 1 := by
  have lim : Tendsto (fun m : ℕ => log (Y m)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hg.integrableOn lim).const_mul (Y j)
  filter_upwards [h.eventually_const_lt (sub_one_lt _)] with M hM
  refine (sub_le_iff_le_add.mp hM.le).trans (add_le_add_left ?_ _)
  have e := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun m => log (Y m)) (n := M) (fun _ _ => hg.intervalIntegrable)
  rw [show log (Y 0) = 0 by simp [Y]] at e
  rw [← e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ =>
    (mul_le_mul_of_nonneg_left (slice hx hg m) (ypos j).le).trans_eq (by ring)

theorem toPrime (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 16 ≤ X →
      ∃ M : ℕ, ∀ j ∈ J X, P X j ≤ C * (Real.log X +
       ∑ m ∈ Finset.range M, weight X m * (Y j * band j m)) := by

  obtain ⟨c,hc,step⟩ := Conjectures.TriangleLogSaving.Wp01 hrh
  have hl : 0 ≤ leftConst := sq_nonneg _
  refine ⟨max 1 (c*(leftConst+14)), le_max_left _ _, ?_⟩
  intro X hx
  have h1 : 1 ≤ X := by linarith
  have hp : 0 < X := by linarith
  have hlog : 1 ≤ log X := (le_log_iff_exp_le hp).mpr (by linarith [exp_one_lt_d9])
  have hs (j : ℕ) : Integrable (G X j) ∧
      P X j ≤ c * (Y j*(∫ t, G X j t)+(1+(j:ℝ))^2/Y j+Y j/X^2) := by
    obtain ⟨Γ,hΓ,hg,he⟩ := step X h1 j
    exact ⟨hg, (identify hΓ).trans_le he⟩
  obtain ⟨M,hM⟩ := ((eventually_all_finset (J X)).mpr
    (fun j _ => truncate hp (hs j).1)).exists
  refine ⟨M,?_⟩
  intro j hj
  have hy : Y j ≤ X := by
    apply (log_le_log_iff (ypos j) hp).mp
    rw [Y,log_pow]
    exact ((Finset.mem_filter.mp hj).2.2).le
  have hu : Y j/X^2 ≤ 1 := (div_le_one (by positivity)).mpr (hy.trans (by nlinarith))
  have hn := mul_le_mul_of_nonneg_left (neg_bound hp (hs j).1) (ypos j).le
  have hu' : Y j * (leftConst / X^2) ≤ leftConst := by
    rw [show Y j * (leftConst / X^2) = Y j/X^2 * leftConst by ring]
    exact mul_le_of_le_one_left hl hu
  have hv : 0 ≤ ∑ m ∈ Finset.range M, weight X m * (Y j * band j m) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (weight_nn _ _) (mul_nonneg (ypos j).le (band_nn _ _))
  refine (hs j).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (add_nonneg (by linarith : 0 ≤ log X) hv)))
  rw [mul_assoc c, ← integral_add_compl measurableSet_Iic (hs j).1 (s := Set.Iic (0:ℝ)),
    Set.compl_Iic, mul_add (Y j)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith only [hn.trans hu', hM j hj, residue j, hu, hlog, hv,
    le_mul_of_one_le_right hl hlog, mul_nonneg hl hv]

end WLo
