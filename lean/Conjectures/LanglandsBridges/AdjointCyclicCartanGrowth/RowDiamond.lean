import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Diamond
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RowRank
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RowOverlap

noncomputable section
open scoped Classical
namespace ACG

variable {A K X : Type} [Fintype A] [Field K]
  {N : A → A → Prop} {b : A → ℕ} {q : A → X → K}
  {d : List A → Module.Dual K (X → K)} {rank : List A → ℕ}

private theorem row_as_pairs (f : List A → K) (l : List A) (i j : A) (r : List A) :
    row q d f l i j r =
      ∑ z : A × A, f (l ++ z.1 :: z.2 :: r) * d [i,j] (mon q [z.1,z.2]) := by
  rw [Fintype.sum_prod_type]
  simp only [row, formAt, map_sum, map_smul, smul_eq_mul]

private theorem row_select (hd : Projections N b q d) {i j : A} (h : N i j)
    (g : A × A → K)
    (hz : ∀ x y, d [i,j] (mon q [x,y]) ≠ 0 → (x,y) ≠ (i,j) → g (x,y) = 0) :
    (∑ z : A × A, g z * d [i,j] (mon q [z.1,z.2])) = g (i,j) := by
  rw [Finset.sum_eq_single_of_mem (i,j) (Finset.mem_univ _)]
  · rw [hd.1 [i,j] (List.isChain_pair.mpr h), mul_one]
  · rintro ⟨x,y⟩ _ hne
    by_cases hc : d [i,j] (mon q [x,y]) = 0
    · exact mul_eq_zero_of_right _ hc
    · exact mul_eq_zero_of_left (hz x y hc hne) _

private theorem row_disjoint (hp : Poset N) (hd : Projections N b q d) (hr : Ranking N rank)
    {f : List A → K} (l t s : List A) {i j k m : A} (h : N i j) (h' : N k m)
    (hf : Done N b q d rank f (l ++ i :: j :: (t ++ k :: m :: s))) :
    row q d f l i j (t ++ k :: m :: s) = row q d f (l ++ i :: j :: t) k m s := by
  let L : A × A → K := fun z ↦ row q d f l i j (t ++ z.1 :: z.2 :: s)
  let R : A × A → K := fun z ↦ row q d f (l ++ z.1 :: z.2 :: t) k m s
  have hL : ∀ x y, d [k,m] (mon q [x,y]) ≠ 0 → (x,y) ≠ (k,m) → L (x,y) = 0 := by
    intro x y hc hne
    apply hf l i j _ h
    simpa only [List.append_assoc, List.cons_append] using
      pair_lower hp hd hr (l ++ i :: j :: t) s h' hc hne
  have hR : ∀ x y, d [i,j] (mon q [x,y]) ≠ 0 → (x,y) ≠ (i,j) → R (x,y) = 0 := by
    intro x y hc hne
    apply hf (l ++ x :: y :: t) k m s h'
    simp only [List.append_assoc, List.cons_append]
    exact pair_lower hp hd hr l (t ++ k :: m :: s) h hc hne
  change L (k,m) = R (i,j)
  rw [← row_select hd h' L hL, ← row_select hd h R hR]
  simp only [L, R, row_as_pairs, List.append_assoc, List.cons_append, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

private theorem row_ordered (hp : Poset N) (hb : BasisOK N b q)
    (hd : Projections N b q d) (hr : Ranking N rank)
    {f : List A → K} {l r m s : List A} {a b' c d' : A}
    (h : N a b') (h' : N c d') (he : l ++ a :: b' :: r = m ++ c :: d' :: s)
    (hf : Done N b q d rank f (l ++ a :: b' :: r)) (hle : l.length ≤ m.length) :
    row q d f l a b' r = row q d f m c d' s := by
  rcases pair_cases he hle with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨t,rfl,rfl⟩
  · rfl
  · exact row_overlap hp hb hd hr l s h h' hf
  · exact row_disjoint hp hd hr l t s h h' hf

theorem row_unique [DecidableEq A] (hp : Poset N) (hb : BasisOK N b q)
    (hd : Projections N b q d) (hr : Ranking N rank)
    {f : List A → K} {l r m s : List A} {a b' c d' : A}
    (h : N a b') (h' : N c d') (he : l ++ a :: b' :: r = m ++ c :: d' :: s)
    (hf : Done N b q d rank f (l ++ a :: b' :: r)) :
    row q d f l a b' r = row q d f m c d' s := by
  rcases le_total l.length m.length with hle | hle
  · exact row_ordered hp hb hd hr h h' he hf hle
  · rw [he] at hf
    exact (row_ordered hp hb hd hr h' h he.symm hf hle).symm

end ACG
