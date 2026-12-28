import Conjectures.TriangleLogSaving.Rl05.PanelScore
import Conjectures.TriangleLogSaving.Rl05.RealWindow

noncomputable section
namespace Twist.RL
open Osc Many MeasureTheory
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {i : ℕ}

def selected (hr : Good A.R) (hi : i < K) : Panel K :=
  ⟨A.b,A.D,A.big,Arena.atIndex hg A.g (drive A.D A.b) i,Arena.atIndex hg A.u (drive A.D A.b) i,
    A.u.n,A.sync,radius K,A.low,A.receive hg A.left hi _,A.receive hg A.right hi _,
    rfl,rfl,rfl,A.R,hr,A.goods⟩

lemma income_mean (hi : i < K) (d : Tune) :
    (∫ v, income A hg d i v) =
      (∫ v, total (Arena.atIndex hg A.u d i) (radius K) A.R.L v) -
       ∫ v, total (Arena.atIndex hg A.g d i) (radius K) A.R.L v :=
  integral_sub (total_integral (A.receive hg A.right hi d) A.R).1
    (total_integral (A.receive hg A.left hi d) A.R).1

lemma income_flat (hi : i < K) :
    (∫ v, income A hg 0 i v) ≤ A.b.w 1660022 := by
  rw [income_mean A hg hi]
  exact Panel.plain_bound A.big (A.receive hg A.left hi 0) (A.receive hg A.right hi 0)
    A.sync.two A.sync.three rfl rfl A.R

lemma income_driven (hi : i < K) (hr : Good A.R) (hv : (selected A hg hr hi).Sufficient) :
    A.b.w 1679979 - A.b.w 1671005 ≤ ∫ v, income A hg (drive A.D A.b) i v := by
  rw [income_mean A hg hi]
  have he := Panel.score (selected A hg hr hi) hv
  exact he

lemma profit_mean (hi : i < K) (hr : Good A.R) (hv : (selected A hg hr hi).Sufficient) :
    A.b.w 1678300 ≤ ∫ v, profit A hg i v := by
  unfold profit
  rw [integral_sub (income_int A hg hi (drive A.D A.b)) (income_int A hg hi 0)]
  refine le_trans ?_ (sub_le_sub (income_driven A hg hi hr hv) (income_flat A hg hi))
  rw [le_sub_iff_add_le,le_sub_iff_add_le]
  exact A.b.add_le (A.b.add (k := 1678301) (by decide) (by decide)) le_rfl
    (by decide) (by decide)

lemma conclude : ∃ G : ℂ → ℂ, Rsv.IsLogGamma G ∧
    ∀ N : ℕ, ∃ K : ℕ, max N 9 ≤ K ∧ reached G K := by
  obtain ⟨D⟩ := device
  obtain ⟨B,hB⟩ := angular D
  refine finish D B ?_
  intro K V G hg hd hb hr i hi
  subst D
  apply profit_mean V hg hi hr
  let P := selected V hg hr hi
  intro j
  exact hB hb P.big P.coupled P.left.armed.toReady P.right.armed.toReady P.center
    P.driveS P.driveU j

end Twist.RL
end
