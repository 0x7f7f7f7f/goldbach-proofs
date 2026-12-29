import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Hyperbolic
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.OriginMatrix
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.CompleteSquare
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ProbeData
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Intersect
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ArcOrder
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Normalize
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Conic
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ArcIdeal
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.FirstTest

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K] [IsAlgClosed K] [CharP K 3]

private theorem split_axes {f d t : O K} (hf : f ∈ axisIdeal (chi * t) ^ 2)
    (ht : onLine t = t) (hn : t ≠ 0) (hp : first f d) :
    ∃ (M : Matrix U U (O K)) (b : U → O K) (w : O K),
      IsUnit M.det ∧ onLine w * t ^ 2 = d ∧
      f = mixed (M.mulVec (fun i => uvar i + b i * (chi * t))) + w * (chi * t) ^ 2 := by
  obtain ⟨B, a, w, hs, he⟩ := form_rep hf
  obtain ⟨hq, hxx, ha, hw⟩ := probe_data hs he ht hn hp
  obtain ⟨hxy, hm⟩ := origin_matrix (B := B.map constantCoeff) (by rw [← Matrix.transpose_map, hs]) hq
  obtain ⟨hu, M, hM, h⟩ := hyperbolic hs hm
  obtain ⟨b, w', hw', hsq⟩ := complete_square a w hs hu hxy hxx ha
  refine ⟨M, b, w', hM, by rw [hw', hw], ?_⟩
  rw [he, hsq, h]

def orderOfLeg (l : L → PowerSeries K) : ℕ :=
  if lzero l theta ≠ 0 then 0 else if c₁ (lzero l) ≠ 0 then 1 else 2

omit [IsAlgClosed K] in
private theorem choose_arcs (l : L → PowerSeries K) :
    ∃ a b : T → O K, moved l a b ∈
      axisIdeal (chi * (if orderOfLeg l = 2 then leg else 1)) ^ 2 := by
  by_cases h : orderOfLeg l = 2
  · rw [ite_eq_left h]
    have h₀ : lzero l theta = 0 := by
      by_contra hn
      simp [orderOfLeg, hn] at h
    have h₁ : c₁ (lzero l) = 0 := by
      by_contra hn
      simp [orderOfLeg, h₀, hn] at h
    obtain ⟨a, b, ha⟩ := conic l h₀ h₁
    exact ⟨a, b, square_intersection _ (moved_mem l a b) (moved_other l a b ha)⟩
  · rw [ite_eq_right h, mul_one]
    exact ⟨0, 0, moved_mem l 0 0⟩

theorem split_moving (l : L → PowerSeries K)
    (h : lzero l theta ≠ 0 ∨ c₁ (lzero l) ≠ 0 ∨ c₂ (lzero l) ≠ 0) :
    ∃ (a b : T → O K) (φ : O K ≃ₐ[K] O K) (u : O K), IsUnit u ∧
      φ (moved l a b) = u * (mixed uvar + chi ^ 2 * leg ^ orderOfLeg l) := by
  let t : O K := if orderOfLeg l = 2 then leg else 1
  have ht : onLine t = t := by
    unfold t
    split
    · exact onLine_leg
    · exact map_one (onLineAlg K)
  have hn : t ≠ 0 := by
    unfold t
    split
    · exact nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
    · exact one_ne_zero
  obtain ⟨a, b, hf⟩ := choose_arcs l
  obtain ⟨M, c, w, hM, hw, he⟩ := split_axes hf ht hn (moved_first l a b)
  exact ⟨a, b, normalize hM c he (arc_order l h (m := orderOfLeg l) rfl hw)⟩

end EMF
