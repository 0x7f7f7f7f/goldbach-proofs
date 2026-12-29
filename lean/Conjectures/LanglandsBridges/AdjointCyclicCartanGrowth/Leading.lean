import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Projectors

noncomputable section
open scoped Classical
namespace ACG

variable {A X K : Type} [Fintype A] [DecidableEq A] [Field K]
    {N : A → A → Prop} {b : A → ℕ} {q : A → X → K} {f : List A → K}

-- Projecting onto a standard pair leaves only its two permutations at the
-- specified cost. For a repeated letter the projected sum has a single term.
private theorem leading_pair {D : List A → Module.Dual K (X → K)}
    (hD : Projections N b q D) (hf : good q f) {d : ℕ}
    (hz : ∀ w, costW b w < d → f w = 0) (l : List A) (i j : A) (r : List A)
    (h : N i j) (he : costW b (l ++ i :: j :: r) = d) :
    f (l ++ i :: j :: r) + f (l ++ j :: i :: r) = 0 := by
  have hs : standard N [i,j] := List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
  let F (p : A × A) := f (l ++ p.1 :: p.2 :: r) * D [i,j] (mon q [p.1,p.2])
  have ht : (∑ p, F p) = 0 := by
    rw [Fintype.sum_prod_type]
    have hh := congrArg (D [i,j]) (hf l r)
    simpa only [formAt, map_sum, map_smul, smul_eq_mul, map_zero, F] using hh
  have hsum : (∑ p ∈ ({(i,j),(j,i)} : Finset (A × A)), F p) = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) ht
    rintro ⟨u,v⟩ _ hu
    change f (l ++ u :: v :: r) * D [i,j] (mon q [u,v]) = 0
    by_cases hz' : D [i,j] (mon q [u,v]) = 0
    · rw [hz', mul_zero]
    rcases hD.2.2 [i,j] [u,v] hs rfl hz' with hlt | hp
    · have hlow : costW b (l ++ u :: v :: r) < d := by
        simp only [costW, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil] at he hlt ⊢
        omega
      rw [hz _ hlow, zero_mul]
    · exact (hu (by simpa [List.perm_pair] using hp)).elim
  have h₁ : F (i,j) = f (l ++ i :: j :: r) := by
    dsimp only [F]
    rw [hD.1 _ hs, mul_one]
  by_cases heq : i = j
  · subst j
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, h₁] at hsum
    rw [hsum, zero_add]
  · have h₂ : F (j,i) = f (l ++ j :: i :: r) := by
      have hm : mon q [j,i] = mon q [i,j] := by
        funext x
        simp [mon, mul_comm]
      dsimp only [F]
      rw [hm, hD.1 _ hs, mul_one]
    rw [Finset.sum_insert (by simp [heq]), Finset.sum_singleton, h₁, h₂] at hsum
    exact hsum

theorem leading_graph (hb : BasisOK N b q) (hf : good q f) (d : ℕ)
    (hz : ∀ w, costW b w < d → f w = 0) :
    graph N (fun w => if costW b w = d then f w else 0) := by
  obtain ⟨D, hD⟩ := get_projections hb
  intro l i j r h
  have ht : costW b (l ++ j :: i :: r) = costW b (l ++ i :: j :: r) :=
    (((List.Perm.swap i j r).append_left l).map b).sum_eq
  simp only [ht]
  by_cases he : costW b (l ++ i :: j :: r) = d
  · rw [ite_eq_left he, ite_eq_left he]
    exact leading_pair hD hf hz l i j r h he
  · rw [ite_eq_right he, ite_eq_right he, zero_add]

end ACG
