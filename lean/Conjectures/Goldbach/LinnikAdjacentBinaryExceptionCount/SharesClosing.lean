import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchSharesTails
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesProgram6

/-! Combine the low-degree simplex bounds and the three projected charges.
Only the two integer fan certificates remain as explicit hypotheses. -/
namespace AdjacentPair.Shares.Cone.Six
open Finset Filter MeasureTheory Packed
open AdjacentPair.Shares.Cone.Expr
open AdjacentPair.Shares.Projection
open scoped Classical Topology
noncomputable section

def walls : List (Form 5) :=
  [Five.factor (-1) 9 (limb 0),limb 1-limb 0,limb 2-limb 1,limb 3-limb 2,
    Five.factor (-2) 9 (limb 4)]

theorem start : (scope 0x109ad9d76685).map chart.T.form = walls ∧
    ∀ i ∈ scope 0x109ad9d76685, i < chart.T.n := by decide +kernel

theorem in_walls {z : Fin 4 → ℝ} (hz : z ∈ window) :
    ∀ a ∈ walls, 0 ≤ linear a (complete z) := by
  intro a ha
  simp only [walls,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · rw [Five.lin_factor _ _ _ (sum_complete z),limb_linear]
    push_cast
    linarith [head_lower hz 0 (by decide)]
  · rw [sub_linear,limb_linear,limb_linear]
    exact sub_nonneg.mpr (head_lt hz 0 1 (by decide) (by decide)).le
  · rw [sub_linear,limb_linear,limb_linear]
    exact sub_nonneg.mpr (head_lt hz 1 2 (by decide) (by decide)).le
  · rw [sub_linear,limb_linear,limb_linear]
    exact sub_nonneg.mpr (head_lt hz 2 3 (by decide) (by decide)).le
  · rw [Five.lin_factor _ _ _ (sum_complete z),limb_linear,last_residual]
    push_cast
    linarith [hz.2.2]

theorem billed {n : ℕ} (h : Win 0x109ad9d76685 n) :
    RatioBound (fun x => ok x ∧
      ∀ i ∈ scope 0x109ad9d76685, 0 ≤ linear (chart.T.form i) x)
      (goal 6 g2 + goal 7 g3 + goal 8 g4) unit n := by
  refine Chart.ratio chart_sound start.2 h ?_
  intro v q t ht hv hd
  have hp : Agrees chart program := same
  exact add_ratio (add_ratio
    (weighted_bill chart chart_sound hp ht hv hd (fun _ hl => hl.six)
      (cap_six chart (fun i => (point_bounds i).2) t))
    (weighted_bill chart chart_sound hp ht hv hd (fun _ hl => hl.seven) (cap_seven chart t)))
    (weighted_bill chart chart_sound hp ht hv hd (fun _ hl => hl.eight) (cap_eight chart t))

theorem close (h₅ : Five.Win 0x165615535f85 12838226969653068008163745)
    (h₆ : Win 0x109ad9d76685 4475886192171806164305980087) : Witness := by
  refine witness_of_ratio (billed h₆) ?_ ?_ (Five.part_four h₅)
  · filter_upwards [ae_fresh 4] with z hf
    intro hz
    refine ⟨⟨⟨z,hz,hf,rfl⟩,?_⟩,?_⟩
    · intro i hi
      apply in_walls hz
      rw [← start.1]
      exact List.mem_map.mpr ⟨i,hi,rfl⟩
    · simp only [Pi.add_apply,goal_eq]
      exact high_le hz
  · norm_num [unit,scale]

end
end AdjacentPair.Shares.Cone.Six
