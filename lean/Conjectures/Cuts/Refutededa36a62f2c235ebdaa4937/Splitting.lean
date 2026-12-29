import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Thin

/-
SPDX-License-Identifier: Apache-2.0
A form of Mycielski's theorem for a countable list of dense open binary relations.
The indexing map need not be injective if the relations allow diagonal pairs.
-/

namespace SepDims359.Splitting
open Set Filter Topology TopologicalSpace Metric

section
variable {Z : Type} [TopologicalSpace Z]

private abbrev Region (Z : Type) [TopologicalSpace Z] :=
  {u : Set Z // IsOpen u ∧ u.Nonempty}

private theorem shrink_pair {R : Set (Z × Z)} (ro : IsOpen R) (rd : Dense R)
    (A B : Region Z) :
    ∃ U V : Region Z, U.val ⊆ A.val ∧ V.val ⊆ B.val ∧ U.val ×ˢ V.val ⊆ R := by
  obtain ⟨⟨x,y⟩, ⟨xa,yb⟩, hr⟩ := rd.inter_open_nonempty _
    (A.property.1.prod B.property.1) (A.property.2.prod B.property.2)
  obtain ⟨u,v,ou,ov,xu,yv,sub⟩ := isOpen_prod_iff.mp ro x y hr
  exact ⟨⟨A.val ∩ u,A.property.1.inter ou,x,xa,xu⟩,
    ⟨B.val ∩ v,B.property.1.inter ov,y,yb,yv⟩,
    inter_subset_left,inter_subset_left,fun _ h => sub ⟨h.1.2,h.2.2⟩⟩

private theorem shrink_family {R : Set (Z × Z)} (ro : IsOpen R) (rd : Dense R)
    {I : Type} (A : I → Region Z) (s : Finset (I × I)) :
    ∃ B : I → Region Z, (∀ i, (B i).val ⊆ (A i).val) ∧
      ∀ i j, (i,j) ∈ s → i ≠ j → (B i).val ×ˢ (B j).val ⊆ R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A,fun _ => Subset.rfl, by simp⟩
  | @insert ij s _ ih =>
    obtain ⟨i,j⟩ := ij
    obtain ⟨B,sub,good⟩ := ih
    by_cases eq : i = j
    · refine ⟨B,sub,?_⟩
      intro u v h ne
      rcases Finset.mem_insert.mp h with h|h
      · cases h; contradiction
      exact good _ _ h ne
    obtain ⟨U,V,su,sv,rel⟩ := shrink_pair ro rd (B i) (B j)
    let T (k : I) := if k = i then U else if k = j then V else B k
    have st (k : I) : (T k).val ⊆ (B k).val := by
      by_cases ki : k = i
      · subst k; simpa [T] using su
      by_cases kj : k = j
      · subst k; simpa [T,Ne.symm eq] using sv
      simp [T,ki,kj]
    refine ⟨T, fun k => (st k).trans (sub k), ?_⟩
    intro u v h ne
    rcases Finset.mem_insert.mp h with h|h
    · cases h; simpa [T,Ne.symm eq] using rel
    exact fun _ z => good u v h ne ⟨st u z.1, st v z.2⟩

private theorem cumulative {R : ℕ → Set (Z × Z)} (o : ∀ n, IsOpen (R n))
    (d : ∀ n, Dense (R n)) (n : ℕ) :
    IsOpen (⋂ i ∈ Finset.range (n+1), R i) ∧ Dense (⋂ i ∈ Finset.range (n+1), R i) := by
  induction n with
  | zero => simpa using And.intro (o 0) (d 0)
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biInter_insert]
    exact ⟨(o _).inter ih.1, (d _).inter_of_isOpen_left ih.2 (o _)⟩

end

private abbrev Row (Z : Type) [TopologicalSpace Z] (n : ℕ) := (Fin n → Bool) → Region Z
private def parent {n : ℕ} (t : Fin (n+1) → Bool) (i : Fin n) := t i.castSucc
private def seg (x : ℕ → Bool) (n : ℕ) (i : Fin n) := x i.val

section
variable {Z : Type} [MetricSpace Z]

private theorem shrink_small (U : Region Z) {ε : ℝ} (he : 0 < ε) :
    ∃ V : Region Z, closure V.val ⊆ U.val ∧ ∀ x ∈ V.val, ∀ y ∈ V.val, dist x y < ε := by
  obtain ⟨p,hp⟩ := U.property.2
  obtain ⟨r,hr,sub⟩ := isOpen_iff.mp U.property.1 p hp
  let a := min (r/2) (ε/2)
  have pa : 0 < a := by unfold a; positivity
  have ra : a < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨⟨ball p a,isOpen_ball,p,mem_ball_self pa⟩,
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball ra).trans sub), ?_⟩
  intro x hx y hy
  have le : a ≤ ε/2 := min_le_right _ _
  linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle x p y,dist_comm y p]

private theorem build_rows [Nonempty Z] (R : ℕ → Set (Z × Z)) (o : ∀ n, IsOpen (R n))
    (d : ∀ n, Dense (R n)) (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) :
    ∃ U : ∀ n, Row Z n, ∀ n,
      (∀ i, closure (U (n+1) i).val ⊆ (U n (parent i)).val) ∧
      (∀ i, ∀ x ∈ (U (n+1) i).val, ∀ y ∈ (U (n+1) i).val, dist x y < ε n) ∧
      (∀ i j, i ≠ j → ∀ k ≤ n, (U (n+1) i).val ×ˢ (U (n+1) j).val ⊆ R k) := by
  classical
  have step (n : ℕ) (A : Row Z n) :
      ∃ B : Row Z (n+1), (∀ i, closure (B i).val ⊆ (A (parent i)).val) ∧
      (∀ i, ∀ x ∈ (B i).val, ∀ y ∈ (B i).val, dist x y < ε n) ∧
      (∀ i j, i ≠ j → ∀ k ≤ n, (B i).val ×ˢ (B j).val ⊆ R k) := by
    obtain ⟨ro,rd⟩ := cumulative o d n
    obtain ⟨W,sw,gw⟩ := shrink_family ro rd (fun i => A (parent i)) Finset.univ
    choose B cb small using fun i => shrink_small (W i) (he n)
    refine ⟨B, fun i => (cb i).trans (sw i),small,?_⟩
    intro i j ne k hk z hz
    have hz' := gw i j (Finset.mem_univ _) ne
      (show z ∈ (W i).val ×ˢ (W j).val from
        ⟨cb i (subset_closure hz.1),cb j (subset_closure hz.2)⟩)
    exact mem_iInter₂.mp hz' k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  choose nextrow sn using step
  let U : ∀ n, Row Z n := Nat.rec (motive := fun n => Row Z n)
    (fun _ => ⟨univ,isOpen_univ,univ_nonempty⟩) nextrow
  exact ⟨U,fun n => sn n (U n)⟩

private theorem point_of_nested [CompleteSpace Z] {ε : ℕ → ℝ} (lim : Tendsto ε atTop (𝓝 0))
    (A : ℕ → Region Z) (cl : ∀ i, closure (A (i+1)).val ⊆ (A i).val)
    (small : ∀ i, ∀ x ∈ (A (i+1)).val, ∀ y ∈ (A (i+1)).val, dist x y < ε i) :
    ∃ p, ∀ n, p ∈ (A n).val := by
  have anti : Antitone (fun i => (A i).val) :=
    antitone_nat_of_succ_le fun i => subset_closure.trans (cl i)
  choose u inu using fun i => (A i).property.2
  have c : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro δ hd
    obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds hd)).exists
    exact ⟨n+1,fun i hi => (small n _ (anti hi (inu i)) _ (inu _)).trans hn⟩
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨p,fun n => cl n (isClosed_closure.mem_of_tendsto hp ?_)⟩
  exact (eventually_ge_atTop (n+1)).mono fun i hi => subset_closure (anti hi (inu i))

end

theorem pairs {Z : Type} [TopologicalSpace Z] [PolishSpace Z] [Nonempty Z]
    (R : ℕ → Set (Z × Z)) (o : ∀ n, IsOpen (R n)) (d : ∀ n, Dense (R n)) :
    ∃ f : (ℕ → Bool) → Z, ∀ x y, x ≠ y → ∀ i, (f x,f y) ∈ R i := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Z
  obtain ⟨ε,_,he,lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  obtain ⟨U,hU⟩ := build_rows R o d ε (fun n => (he n).1)
  choose f hf using fun x => point_of_nested lim (fun i => U i (seg x i))
    (fun i => (hU i).1 _) (fun i => (hU i).2.1 _)
  refine ⟨f,?_⟩
  intro x y ne i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let n := max i j
  have diff : seg x (n+1) ≠ seg y (n+1) := by
    intro eq
    exact hj (congrFun eq ⟨j,Nat.lt_succ_of_le (le_max_right i j)⟩)
  exact (hU n).2.2 _ _ diff i (le_max_left _ _) ⟨hf x _,hf y _⟩

end SepDims359.Splitting