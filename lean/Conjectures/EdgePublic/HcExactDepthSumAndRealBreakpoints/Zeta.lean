import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Base

noncomputable section
open Finset
open scoped Classical
namespace Depth

private theorem coeff {α : Type} [Fintype α] (g : Finset α → ℤ) :
    ∃ c : Finset α → ℚ, ∀ A : Finset α, ∑ s ∈ A.powerset, c s = (g A : ℚ) := by
  let Z : (Finset α → ℚ) →ₗ[ℚ] (Finset α → ℚ) :=
    { toFun := fun c A => ∑ s ∈ A.powerset, c s
      map_add' := by intros; ext; simp [sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum] }
  have hi : Function.Injective Z := by
    intro c d e
    funext A
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      have E : ∑ s ∈ A.powerset, (c s - d s) = 0 := by
        rw [sum_sub_distrib, sub_eq_zero]
        exact congrFun e A
      rw [sum_eq_single A] at E
      · exact sub_eq_zero.mp E
      · intro s hs hn
        exact sub_eq_zero.mpr (ih s (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hn⟩))
      · simp
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective hi (fun A => (g A : ℚ))
  exact ⟨c, fun A => congrFun hc A⟩

private def top0 (T : Finset ℝ) : ℝ :=
  (insert 0 T).max' ⟨0, mem_insert_self _ _⟩

private def stepLen (S : Finset ℝ) (t : ℝ) : ℝ :=
  t - top0 (S.filter (fun u => u < t))

private theorem telesc (S T : Finset ℝ)
    (ht : ∀ t ∈ T, 0 ≤ t)
    (he : ∀ t ∈ T, S.filter (fun u => u < t) = T.filter (fun u => u < t)) :
    ∑ t ∈ T, stepLen S t = top0 T := by
  induction T using Finset.induction_on_max with
  | empty => simp [top0]
  | insert a T ha ih =>
    have hd : a ∉ T := fun h => (ha a h).false
    have hp : S.filter (fun u => u < a) = T := by
      rw [he a (mem_insert_self _ _), filter_insert, ite_eq_right (lt_irrefl a)]
      exact filter_true_of_mem ha
    have hm : top0 (insert a T) = a := by
      apply (max'_eq_iff _ _ _).mpr
      refine ⟨mem_insert_of_mem (mem_insert_self _ _), ?_⟩
      intro b hb
      simp only [mem_insert] at hb
      rcases hb with rfl | rfl | hb
      · exact ht _ (mem_insert_self _ _)
      · exact le_rfl
      · exact (ha b hb).le
    rw [sum_insert hd, ih (fun t h => ht t (mem_insert_of_mem h)), hm]
    · unfold stepLen
      rw [hp, sub_add_cancel]
    · intro t h
      rw [he t (mem_insert_of_mem h), filter_insert, ite_eq_right (not_lt.mpr (ha t h).le)]

private theorem steps_to (S : Finset ℝ) (hs : ∀ t ∈ S, 0 ≤ t) (a : ℝ) (ha : a ∈ S) :
    ∑ t ∈ S with t ≤ a, stepLen S t = a := by
  rw [telesc S _ (fun t h => hs t (mem_filter.mp h).1)]
  · apply (max'_eq_iff _ _ _).mpr
    refine ⟨mem_insert_of_mem (mem_filter.mpr ⟨ha, le_rfl⟩), ?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hs _ ha
    · exact (mem_filter.mp ht).2
  · intro t ht
    ext u
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2.le.trans (mem_filter.mp ht).2⟩, h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩

theorem expand {α : Type} [Fintype α] (g : Finset α → ℤ) (h : g ∅ = 0) :
    ∃ c : Finset α → ℚ, ∀ X : α → ℝ, (∀ i, 0 ≤ X i) →
      layer g X = ∑ s : Finset α, (c s : ℝ) * lo s X := by
  obtain ⟨c,hc⟩ := coeff g
  refine ⟨c, ?_⟩
  intro X hX
  let S := univ.image X
  let cut := fun t : ℝ => univ.filter (fun i => t ≤ X i)
  have hS : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact hX i
  have hg (t : ℝ) : (g (cut t) : ℝ) =
      ∑ s : Finset α, if s ⊆ cut t then (c s : ℝ) else 0 := by
    rw [← sum_filter]
    have e : univ.filter (fun s => s ⊆ cut t) = (cut t).powerset := by
      ext; simp
    rw [e]
    have H := congrArg (fun r : ℚ => (r : ℝ)) (hc (cut t))
    simpa using H.symm
  change ∑ t ∈ S, stepLen S t * (g (cut t) : ℝ) = _
  simp_rw [hg, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro s _
  by_cases hs : s.Nonempty
  · have e (t : ℝ) : s ⊆ cut t ↔ t ≤ s.inf' hs X := by
      rw [le_inf'_iff]
      simp [Finset.subset_iff, cut]
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' hs X
    have ha : s.inf' hs X ∈ S := mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
    rw [lo, dite_eq_left hs, ← steps_to S hS _ ha, mul_sum, sum_filter]
    refine sum_congr rfl ?_
    intro t _
    by_cases ht : t ≤ s.inf' hs X <;> simp [e, ht, mul_comm]
  · have h0 : c ∅ = 0 := by simpa [h] using hc ∅
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp [h0]

end Depth
