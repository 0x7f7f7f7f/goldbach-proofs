import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesScore4
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesData4

/-! Exact four-factor bound. The rational fan certificate evaluates the
decision tree on the complement of the visible region. -/
namespace AdjacentPair.Shares.Cone.Four
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone.Expr
open scoped Classical Topology
noncomputable section
variable {z : Fin 3 → ℝ}

theorem row (hz : z ∈ domain (1/9) 3) :
    1/9 < z 0 ∧ z 0 < z 1 ∧ z 1 < z 2 ∧ z 2 < complete z 3 ∧
      z 0 + z 1 + z 2 + complete z 3 = 1 :=
  ⟨hz.2 0,hz.1 (show (0:Fin 4) < 1 by decide),hz.1 (show (1:Fin 4) < 2 by decide),
    hz.1 (show (2:Fin 4) < 3 by decide),
    by
      have h : ∑ i : Fin 4, complete z i = 1 := sum_complete z
      rw [Fin.sum_univ_four] at h
      exact h⟩

theorem row_pos (hz : z ∈ domain (1/9) 3) : ∀ i, 0 < z i ∧ z i < 1 := by
  obtain ⟨hx,hy,hu,hr,hs⟩ := row hz
  intro i
  fin_cases i <;> simp <;> constructor <;> linarith

theorem gates_open (hz : z ∈ domain (1/9) 3) (hr : complete z 3 ≤ 2/5)
    (_hr' : 13/36 < complete z 3) (t : Finset (Fin 3)) (ht : t.Nonempty)
    (ht' : t ≠ univ)
    (hl : 1-2*complete z 3 < ∑ i ∈ t, z i) (hu : 27*(∑ i ∈ t, z i) < 1+18*complete z 3) :
    z ∈ region 3 := by
  obtain ⟨hx,hy,hz',hw,hs⟩ := row hz
  refine mem_region_long (by decide) (by decide) (row_pos hz) ht ht' ?_
  simp only [LongInside,Fin.sum_univ_three]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
    by linarith,?_⟩
  intro i _
  have hi : 1/9 < z i := by simpa [complete] using hz.2 i.castSucc
  linarith

theorem high_open (hz : z ∈ domain (1/9) 3) (hf : Fresh (complete z))
    (hr : 2/5 < complete z 3) : z ∈ region 3 := by
  obtain ⟨hx,hy,hz',hw,hs⟩ := row hz
  rcases lt_or_gt_of_ne (wall_three hf (sum_complete z)) with hr' | hr'
  swap
  · exact mem_region_short (by decide) (by decide) (row_pos hz)
      (by rw [Fin.sum_univ_three]; linarith)
  have hn : 1-2*complete z 3 ≠ z 1 := by
    have h := hf (aff (-1) 2 (axis 3) + axis 1) ⟨Pi.single 0 1,
      by norm_num [linear,aff,axis,Fin.sum_univ_four,Pi.single_apply]⟩
    rw [linear_add,LinearMap.add_apply,lin_aff _ _ _ (sum_complete z),lin_axis,lin_axis] at h
    push_cast at h
    change -1 + 2 * complete z 3 + z 1 ≠ 0 at h
    intro he;exact h (by linarith)
  rcases lt_or_gt_of_ne hn with hj | hj
  · refine mem_region_long (t := {1}) (by decide) (by decide) (row_pos hz)
      (by simp) (by decide) ?_
    simp only [LongInside,Fin.sum_univ_three,sum_singleton,mem_singleton,forall_eq]
    split_ands <;> linarith
  rcases le_total (z 2) (z 0+z 1) with hu | hu
  · refine mem_region_long (t := {2}) (by decide) (by decide) (row_pos hz)
      (by simp) (by decide) ?_
    simp only [LongInside,Fin.sum_univ_three,sum_singleton,mem_singleton,forall_eq]
    split_ands <;> linarith
  · refine mem_region_long (t := {0,1}) (by decide) (by decide) (row_pos hz)
      (by simp) (by decide) ?_
    simp only [LongInside,Fin.sum_univ_three,sum_pair (show (0:Fin 3) ≠ 1 by decide),
      mem_insert,mem_singleton]
    refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
      by linarith,?_⟩
    rintro i (rfl | rfl) <;> linarith

theorem at_nonzero (hz : z ∈ domain (1/9) 3) (hf : Fresh (complete z))
    (hv : value 3 z ≠ 0) : main.eval (complete z) / 800 = value 3 z := by
  have he : value 3 z =
      if z ∈ region 3 then 0 else 1 + twoMarks 4 (complete z) := by
    rw [value,Pi.add_apply,Pi.add_apply,Pi.one_apply,Pi.one_apply,
      fiveMarks, step_small (by decide),fourMarks,step_small (by decide),threeMarks, add_comm,
      step_current hz]
  have hn : z ∉ region 3 := fun h => hv (by simp [he,h])
  have hr : complete z 3 ≤ 2/5 := le_of_not_gt fun h => hn (high_open hz hf h)
  rw [he,ite_eq_right_of_eq_false _ _ (eq_false hn),hidden_eq hf (sum_complete z) hz.1 hz.2 hr,
    ev_main (sum_complete z) hr,ev_hidden hf (sum_complete z)]
  · ring
  intro h t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h' => hn (gates_open hz hr h {0} (by simp) (by decide)
      (by simpa only [sum_singleton,lin_axis] using! h'.1)
      (by simpa only [sum_singleton,lin_axis] using! h'.2))
  · exact fun h' => hn (gates_open hz hr h {1} (by simp) (by decide)
      (by simpa only [sum_singleton,lin_axis] using! h'.1)
      (by simpa only [sum_singleton,lin_axis] using! h'.2))
  · exact fun h' => hn (gates_open hz hr h {2} (by simp) (by decide)
      (by simpa only [sum_singleton,lin_axis] using! h'.1)
      (by simpa only [sum_singleton,lin_axis] using! h'.2))
  · exact fun h' => hn (gates_open hz hr h {0,1} (by simp) (by decide)
      (by simpa [linear_add,lin_axis] using! h'.1)
      (by simpa [linear_add,lin_axis] using! h'.2))
  · exact fun h' => hn (gates_open hz hr h {0,2} (by simp) (by decide)
      (by simpa [linear_add,lin_axis] using! h'.1)
      (by simpa [linear_add,lin_axis] using! h'.2))
  · exact fun h' => hn (gates_open hz hr h {1,2} (by simp) (by decide)
      (by simpa [linear_add,lin_axis] using! h'.1)
      (by simpa [linear_add,lin_axis] using! h'.2))

theorem in_walls (hz : z ∈ domain (1/9) 3) : ∀ i ∈ walls, 0 ≤ linear i (complete z) := by
  intro i hi
  simp only [walls,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rw [lin_aff _ _ _ (sum_complete z),lin_axis]
    push_cast
    linarith [hz.2 0]
  · rw [lin_sub,lin_axis,lin_axis]
    exact sub_nonneg.mpr (hz.1 (by decide : (0:Fin 4)<1)).le
  · rw [lin_sub,lin_axis,lin_axis]
    exact sub_nonneg.mpr (hz.1 (by decide : (1:Fin 4)<2)).le
  · rw [lin_sub,lin_axis,lin_axis]
    exact sub_nonneg.mpr (hz.1 (by decide : (2:Fin 4)<3)).le

theorem part_three : part 3 ≤ 184271/1000000 := by
  obtain ⟨b,hb,hp⟩ := verified
  have H := (sheet_bound dot_eq hb).part (d := 3) (by
    filter_upwards [ae_fresh 3] with z hf
    intro hz hv
    refine ⟨⟨⟨hf,sum_complete z⟩,in_walls hz⟩,?_⟩
    rw [at_nonzero hz hf hv])
  change b.price (cost grid dot) 4 = _ at hp
  rw [hp] at H
  norm_num [Nat.factorial,scale] at H
  linarith only [H]

theorem witness_of_high_parts (h : ∑ d ∈ Icc 4 7, part d < 32859/1000000) : Witness := by
  apply witness_of_remaining
  rw [show (Icc 2 7 : Finset ℕ) = insert 2 (insert 3 (Icc 4 7)) by decide,
    sum_insert (by decide),sum_insert (by decide)]
  linarith only [h,Three.part_two,part_three]

end
end AdjacentPair.Shares.Cone.Four
