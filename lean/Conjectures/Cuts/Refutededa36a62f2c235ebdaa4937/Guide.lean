import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Crossing
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Thin

/-
SPDX-License-Identifier: Apache-2.0
Fix one point in Baire space avoiding the countably many tests of the two
sides and all restrictions at the chosen rationally specified crossings.
-/
namespace SepDims359
open Set Filter Topology PiNat
open Ishiki.M1M3.CompactOpenPairTests
variable {D : Coloring}

def Stable (p : Pt) (O : Set D.space) :=
  ∀ (z : Step) (a : ℚ), vertical D z a ∈ O →
    ∃ m, ∀ k ≥ m, ∀ d : ℚ, vertical D (z.bump p k d) a ∈ O

private theorem test_away (O : Set D.space) (op : IsOpen O) (z : Step) (a : ℚ) :
    ∃ K : Set Pt, IsCompact K ∧ (vertical D z a ∈ O →
      ∀ (p : Pt) (k : ℕ), Disjoint K (cylinder p k) →
        ∀ d : ℚ, vertical D (z.bump p k d) a ∈ O) := by
  by_cases inside : vertical D z a ∈ O
  · obtain ⟨W,ow,rfl⟩ := isOpen_induced_iff.mp op
    let h := fun f : MapR => ((a : ℝ),f)
    have cv : Continuous h := continuous_const.prodMk continuous_id
    have hw : z.fn ∈ h ⁻¹' W := inside
    obtain ⟨⟨K,n⟩,⟨ck,_⟩,sub⟩ := (neighborhood_basis z.fn).mem_iff.mp
      ((ow.preimage cv).mem_nhds hw)
    refine ⟨K,ck,fun _ p k away d => ?_⟩
    change (z.bump p k d).fn ∈ h ⁻¹' W
    apply sub
    intro y hy
    change dist ((z.bump p k d).val y) (z.val y) < (1/2 : ℝ)^n
    rw [Step.bump_val,ite_eq_right (disjoint_left.mp away hy),add_zero,dist_self]
    positivity
  · exact ⟨∅,isCompact_empty,fun h => (inside h).elim⟩

theorem stable_off (O : Set D.space) (op : IsOpen O) :
    ∃ S, Thin S ∧ ∀ p ∉ S, Stable p O := by
  choose K c good using test_away O op
  refine ⟨⋃ z, ⋃ a, K z a, thin_iUnion fun z => thin_all_compacts (K z) (c z),?_⟩
  intro p out z a h
  have miss : p ∉ K z a := fun hp => out (mem_iUnion₂.mpr ⟨z,a,hp⟩)
  obtain ⟨m,hm⟩ := exists_disjoint_cylinder (c z a).isClosed miss
  exact ⟨m,fun k mk => good z a h p k (hm.mono_right (cylinder_anti p mk))⟩

namespace Wall
variable (B : Wall D)

structure Guide where
  point : Pt
  time : Step → ℚ → ℚ → ℝ
  fit : ∀ z (a b : ℚ), (a : ℝ) ∈ B.L z → (b : ℝ) ∈ B.R z →
    time z a b ∈ uIcc (a : ℝ) b ∧ B.Crossing z (time z a b)
  safe : ∀ z a b, point ∉ D.K (time z a b)
  sl : Stable point B.left
  sr : Stable point B.right

theorem guide_exists : Nonempty B.Guide := by
  obtain ⟨L,l,sl⟩ := stable_off _ B.ol
  obtain ⟨R,r,sr⟩ := stable_off _ B.oright
  obtain ⟨t,fit⟩ := B.times
  let E := ⋃ z, ⋃ a, ⋃ b, D.K (t z a b)
  have thin : Thin E := thin_iUnion fun z => thin_iUnion fun a =>
    thin_iUnion fun b => D.thin (t z a b)
  obtain ⟨p,_,out⟩ := not_subset.mp
    (show ¬ univ ⊆ L ∪ R ∪ E from fun h => not_thin_univ (((l.union r).union thin).mono h))
  exact ⟨⟨p,t,fit,fun z a b hp => out (Or.inr
    (mem_iUnion.mpr ⟨z,mem_iUnion₂.mpr ⟨a,b,hp⟩⟩)),
    sl p (fun h => out (Or.inl (Or.inl h))), sr p (fun h => out (Or.inl (Or.inr h)))⟩⟩

end Wall
end SepDims359
