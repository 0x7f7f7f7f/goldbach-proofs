import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Quadrics

noncomputable section
open scoped Classical
namespace ACG

variable {A K X : Type} [Field K] {N : A → A → Prop} {b : A → ℕ}
  {q : A → X → K} {d : List A → Module.Dual K (X → K)} {rank : List A → ℕ}

private def RankLE (r : List A → ℕ) (v w : List A) : Prop :=
  v = w ∨ r v < r w

private theorem rank_trans {u v w : List A} (h₁ : RankLE rank u v) (h₂ : RankLE rank v w) :
    RankLE rank u w := by
  rcases h₁ with rfl | h₁
  · exact h₂
  rcases h₂ with rfl | h₂
  · exact Or.inr h₁
  exact Or.inr (h₁.trans h₂)

private theorem rank_front (hr : Ranking N rank) (l s t : List A) (x : A)
    (hs : ∀ y ∈ s, N y x) :
    RankLE rank (l ++ x :: (s ++ t)) (l ++ (s ++ x :: t)) := by
  induction s generalizing l with
  | nil => exact Or.inl rfl
  | cons y s ih =>
    refine rank_trans (v := l ++ y :: x :: (s ++ t)) ?_ ?_
    · by_cases he : y = x
      · subst y
        exact Or.inl rfl
      · exact Or.inr (hr l y x _ (hs y (by simp)) he)
    · simpa only [List.append_assoc, List.nil_append, List.cons_append] using
        ih (l ++ [y]) (fun z hz => hs z (List.mem_cons_of_mem _ hz))

private theorem rank_perm (hr : Ranking N rank) (l t : List A) {v w : List A}
    (hw : w.Pairwise N) (hv : v.Perm w) :
    RankLE rank (l ++ (v ++ t)) (l ++ (w ++ t)) := by
  induction v generalizing l w with
  | nil =>
    rw [← hv.nil_eq]
    exact Or.inl rfl
  | cons x v ih =>
    obtain ⟨s, r, rfl⟩ := List.append_of_mem (hv.mem_iff.mp (List.mem_cons_self ..))
    obtain ⟨hs, hxr, hc⟩ := List.pairwise_append.mp hw
    have hw' : (s ++ r).Pairwise N :=
      List.pairwise_append.mpr ⟨hs, (List.pairwise_cons.mp hxr).2,
        fun y hy z hz => hc y hy z (List.mem_cons_of_mem _ hz)⟩
    have hv' : v.Perm (s ++ r) := (hv.trans List.perm_middle).cons_inv
    refine rank_trans (v := l ++ x :: ((s ++ r) ++ t)) ?_ ?_
    · simpa only [List.append_assoc, List.nil_append, List.cons_append] using
        ih (l ++ [x]) hw' hv'
    · simpa only [List.append_assoc, List.cons_append] using
        rank_front hr l s (r ++ t) x (fun y hy => hc y hy x (by simp))

private theorem projected_lower (hp : Poset N) (hd : Projections N b q d) (hr : Ranking N rank)
    (l t : List A) {v w : List A} (hw : standard N w) (hlen : w.length = v.length)
    (hc : d w (mon q v) ≠ 0) (hne : v ≠ w) :
    LowerRank b rank (l ++ (v ++ t)) (l ++ (w ++ t)) := by
  rcases hd.2.2 w v hw hlen hc with hcost | hv
  · left
    simp only [costW, List.map_append, List.sum_append]
    exact Nat.add_lt_add_left (Nat.add_lt_add_right hcost _) _
  · right
    refine ⟨((hv.append_right t |>.append_left l).map b).sum_eq, ?_⟩
    let _ : Trans N N N := ⟨hp.trans⟩
    rcases rank_perm hr l t (List.IsChain.pairwise hw) hv with he | ht
    · exact (hne (List.append_cancel_right (List.append_cancel_left he))).elim
    · exact ht

theorem pair_lower (hp : Poset N) (hd : Projections N b q d) (hr : Ranking N rank)
    (l t : List A) {i j x y : A} (h : N i j)
    (hc : d [i,j] (mon q [x,y]) ≠ 0) (hne : (x,y) ≠ (i,j)) :
    LowerRank b rank (l ++ x :: y :: t) (l ++ i :: j :: t) := by
  refine projected_lower hp hd hr l t (v := [x,y])
    (List.IsChain.cons_cons h (.singleton j)) rfl hc ?_
  exact fun he => hne (by simpa using he)

theorem triple_lower (hp : Poset N) (hd : Projections N b q d) (hr : Ranking N rank)
    (l t : List A) {i j k x y z : A} (h : N i j) (h' : N j k)
    (hc : d [i,j,k] (mon q [x,y,z]) ≠ 0) (hne : (x,y,z) ≠ (i,j,k)) :
    LowerRank b rank (l ++ x :: y :: z :: t) (l ++ i :: j :: k :: t) := by
  refine projected_lower hp hd hr l t (v := [x,y,z])
    (List.IsChain.cons_cons h (.cons_cons h' (.singleton k))) rfl hc ?_
  exact fun he => hne (by simpa using he)

end ACG
