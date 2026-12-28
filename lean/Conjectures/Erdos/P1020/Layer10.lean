import Conjectures.Erdos.P1020.Layer9
import Conjectures.Erdos.P1020.Range1
import Conjectures.Erdos.P1020.Range2
import Conjectures.Erdos.P1020.Range3
import Conjectures.Erdos.P1020.Range4
import Conjectures.Erdos.P1020.Range5

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Erdos1020General.FixedLayerScoreJoin
section
open Finset
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice Box
variable {m r a b c d g : ℕ} {t : Tree} {l l' : List T} {rest : ℕ → ℝ}
theorem run_few (ok : check few l g t ⟨a,b,c,d⟩ = true) (h2 : 2 ≤ a) (h3 : 3 ≤ c)
    (hm : a ≤ m ∧ (b = 0 ∨ m ≤ b)) (hr : c ≤ r ∧ (d = 0 ∨ r ≤ d))
    (gap : gapOf m r = (g:ℝ)/(100:ℕ)) : Pass m r (fewRest m r) l :=
  check_sound ⟨rfl,rfl,rfl,rfl,rfl,rfl,gap⟩ (few_valid (h2.trans hm.1) (h3.trans hr.1))
    t ⟨a,b,c,d⟩ h2 h3 hm hr ok
theorem run_many (ok : check many l g t ⟨a,b,c,d⟩ = true) (h2 : 2 ≤ a) (h3 : 3 ≤ c)
    (hm : a ≤ m ∧ (b = 0 ∨ m ≤ b)) (hr : c ≤ r ∧ (d = 0 ∨ r ≤ d))
    (gap : gapOf m r = (g:ℝ)/(100:ℕ)) : Pass m r (manyRest m r) l :=
  check_sound ⟨rfl,rfl,rfl,rfl,rfl,rfl,gap⟩ (many_valid (h2.trans hm.1) (h3.trans hr.1))
    t ⟨a,b,c,d⟩ h2 h3 hm hr ok
theorem Pass.left (h : Pass m r rest (l++l')) : Pass m r rest l :=
  fun t ht => h t (List.mem_append_left _ ht)
theorem Pass.right (h : Pass m r rest (l++l')) : Pass m r rest l' :=
  fun t ht => h t (List.mem_append_right _ ht)

theorem ranges (hr : 3 ≤ r) : r = 3 ∨ r = 4 ∨ (5 ≤ r ∧ r ≤ 6) ∨ (7 ≤ r ∧ r ≤ 23) ∨ 24 ≤ r := by
  omega
theorem pass_two (hr : 3 ≤ r) : Pass 2 r (fewRest 2 r) fewTwo := by
  rcases ranges hr with h | h | h | h | h
  · exact run_few m2a (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m2b (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m2c (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m2d (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m2e (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
theorem pass_few (hm : 3 ≤ m) (h7 : m ≤ 7) (hr : 3 ≤ r) : Pass m r (fewRest m r) fewMore := by
  rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with e | e | e | e | e <;>
    rcases ranges hr with h | h | h | h | h
  · exact run_few m3a (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m3b (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m3c (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m3d (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m3e (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m4a (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m4b (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m4c (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m4d (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m4e (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m5a (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m5b (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m5c (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m5d (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m5e (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m6a (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m6b (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m6c (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m6d (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m6e (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m7a (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m7b (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m7c (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m7d (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
  · exact run_few m7e (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))
theorem pass_many (hm : 8 ≤ m) (hr : 3 ≤ r) : Pass m r (manyRest m r) manyMore ∨
    (24 ≤ m ∧ 24 ≤ r ∧ Pass m r (manyRest m r) manyCorner) := by
  rcases le_or_gt m 23 with u | u <;> rcases ranges hr with h | h | h | h | h
  · exact .inl (run_many m8a (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inl (run_many m8b (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inl (run_many m8c (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inl (run_many m8d (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inl (run_many m8e (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inl (run_many m24a (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inl (run_many m24b (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inl (run_many m24c (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inl (run_many m24d (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num)))
  · exact .inr ⟨u,h,run_many m24e (by decide) (by decide) (by omega) (by omega) (by (unfold gapOf; split_ifs <;> first | (exfalso; omega) | norm_num))⟩
theorem all_pass (hm : 2 ≤ m) (hr : 3 ≤ r) : ∃ rest, Pass m r rest P.common ∧
    Low m r rest ∧ (m = 2 → Pass m r rest P.two) ∧
    ((rest = fewRest m r ∧ Pass m r rest P.Few.checks) ∨
      (rest = manyRest m r ∧ Pass m r rest P.Many.checks)) := by
  rcases le_or_gt m 7 with h7 | h7
  · refine ⟨fewRest m r,?_⟩
    rcases hm.eq_or_lt with e | h3
    · subst e
      have p := pass_two hr
      exact ⟨p.left,.inl rfl,fun _ => p.right.left,.inl ⟨rfl,p.right.right⟩⟩
    have p := pass_few h3 h7 hr
    exact ⟨p.left,.inr (.inl p.right.left),fun e => by omega,.inl ⟨rfl,p.right.right⟩⟩
  refine ⟨manyRest m r,?_⟩
  rcases pass_many h7 hr with p | ⟨u,v,p⟩
  · exact ⟨p.left,.inr (.inl p.right.left),fun e => by omega,.inr ⟨rfl,p.right.right⟩⟩
  exact ⟨p.left,.inr (.inr ⟨u,v,p.right.left⟩),fun e => by omega,.inr ⟨rfl,p.right.right⟩⟩
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreBounds
section
open Finset EMC
noncomputable section
namespace Erdos1020.FixedLayer
open Slice Score Box
variable {n m r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem gap_pos (m r : ℕ) : 0 < gapOf m r := by unfold gapOf; split_ifs <;> norm_num
theorem exterior_gain (o : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (pop : n = (m+1)*r-1) (ls : LSStatement m r) (lu : LSStatement (m+1) (r-1))
    (lo : LSStatement m (r-1)) : need m r < mass m r G H (Score.ext n (m+1)) := by
  have p := initial hm hr pop
  have hit : ∃ X ∈ G, X ⊆ Score.ext n (m+1) := by
    obtain ⟨X,hX,far⟩ := o.exterior
    exact ⟨X,hX,fun i hi => mem_filter.mpr ⟨mem_univ i,far i hi⟩⟩
  obtain ⟨rest,_,_,_,c⟩ := all_pass hm hr
  rcases c with ⟨rfl,c⟩ | ⟨rfl,c⟩
  · exact few_gain p o hit lo c
  exact many_gain p o hit ls lu c
theorem prefix_of (o : Balanced (m+1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (pop : n = (m+1)*r-1) (ls : LSStatement m r) (lu : LSStatement (m+1) (r-1))
    (lo : LSStatement m (r-1)) (u : above m r G H ≤ 13/100) :
    PrefixGap m r G H (nearScale m r) := by
  have hr' : 2 ≤ r := by omega
  have a := up_pos (by omega : 2 ≤ m+1) hr'
  have b := low_pos (by omega : 2 ≤ m+1) hr'
  have A := up_pos hm hr'
  have B := mul_pos (low_pos hm hr') (small_parts hm hr).2.2.2.2.2
  have h0 := near_pos hm hr
  let l := min (upWeight m r/upWeight (m+1) r) (lowWeight m r*wide m r/lowWeight (m+1) r)
  have l0 : 0 < l := lt_min (div_pos A a) (div_pos B b)
  have gain := exterior_gain o hm hr pop ls lu lo
  refine prefix_gap (l := l) o hm hr' pop hr h0
    (peak_one hm hr (o.edge (by omega) (by omega) pop) u) l0.le
    ((le_div_iff₀ a).mp (min_le_left _ _)) ((le_div_iff₀ b).mp (min_le_right _ _)) ?_
  change gapOf m r*(m*nearScale m r)/(lowWeight (m+1) r*l) < _ at gain
  rw [div_lt_iff₀ (mul_pos b l0)] at gain
  linarith only [gain]
theorem prefix_gap_target : PrefixGapTarget :=
  fun _ _ hm hr ls lu lo _ _ o u => prefix_of o.toBalanced hm hr rfl ls lu lo u
theorem score_bounds : ScoreBoundsTarget := by
  intro m r hm hr ls lu lo G H s
  have o := s.toBalanced
  obtain ⟨rest,c,w,two,_⟩ := all_pass hm hr
  have gap := fun u => prefix_of o hm hr rfl ls lu lo u
  have near := fun u => near_range_of o hm hr rfl c two u
  refine ⟨small_of o hm hr rfl ls c,
    fun _ => second_of o hm hr rfl ls c w le_rfl (far_near hm hr),
    far_range_of o hm hr rfl ls c,
    fun _ => second_of o hm hr rfl ls c w (far_near hm hr) le_rfl,near,gap,fun u => ?_⟩
  refine Score.threshold o hm (by omega) rfl (near_pos hm hr) (gap_pos m r) (fun i => ?_) (gap u)
  obtain ⟨a,b⟩ := near u i
  refine ⟨le_trans ?_ a,b⟩
  split_ifs <;> norm_num
end Erdos1020.FixedLayer
end
end

