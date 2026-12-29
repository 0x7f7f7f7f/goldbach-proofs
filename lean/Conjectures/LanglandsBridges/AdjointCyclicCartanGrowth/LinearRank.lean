import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Words

noncomputable section
open scoped Classical
namespace ACG

-- Count ordered pairs of positions whose letters are related in the given order.
private def inversions {A : Type} (N : A → A → Prop) : List A → ℕ
  | [] => 0
  | a :: w => inversions N w + (w.map fun b => if N a b then 1 else 0).sum

theorem linear_rank {A : Type} [Fintype A] [DecidableEq A] {N : A → A → Prop} (hp : Poset N) :
    ∃ r : List A → ℕ, ∀ (l : List A) (a b : A) (t : List A), N a b → a ≠ b →
      r (l ++ b :: a :: t) < r (l ++ a :: b :: t) := by
  refine ⟨inversions N, ?_⟩
  intro l a b t hab hne
  have hba : ¬ N b a := fun h => hne (hp.antisymm hab h)
  induction l with
  | nil =>
    simp only [List.nil_append, inversions, List.map_cons, List.sum_cons, ite_eq_left hab,
      ite_eq_right hba]
    omega
  | cons x l ih =>
    have he := (((List.Perm.swap a b t).append_left l).map
      (fun y => if N x y then (1 : ℕ) else 0)).sum_eq
    rw [List.cons_append, List.cons_append, inversions, inversions, he]
    exact Nat.add_lt_add_right ih _

variable {A : Type} [Fintype A] [DecidableEq A] {N : A → A → Prop}
    {K : Type} [Field K] [CharZero K] {f : List A → K}

private theorem graph_perm_zero (hp : Poset N) (hf : graph N f) (w : List A)
    (hz : ∀ u : List A, u.Perm w → normal N u → f u = 0) : f w = 0 := by
  obtain ⟨r, hr⟩ := linear_rank hp
  induction w using WellFounded.induction (measure r).wf with
  | h w ih =>
    by_contra hn
    apply hn
    apply hz _ (List.Perm.refl w)
    rw [normal, List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b l t hw hab
    subst w
    have he := hf l a b t hab
    by_cases h : a = b
    · subst b
      rw [← two_mul] at he
      exact hn ((mul_eq_zero.mp he).resolve_left (by norm_num))
    · have hs := (List.Perm.swap a b t).append_left l
      have hv := ih _ (hr l a b t hab h) (fun v hv => hz v (hv.trans hs))
      rw [hv, add_zero] at he
      exact hn he

theorem graph_missing_zero {S : Finset A} {n : ℕ} (hp : Poset N) (hf : graph N f)
    (hz : ∀ w : List A, w.length = n → ¬ S ⊆ w.toFinset → normal N w → f w = 0)
    (w : List A) (hw : w.length = n) (hm : ¬ S ⊆ w.toFinset) : f w = 0 := by
  apply graph_perm_zero hp hf
  intro u hu
  have he : u.toFinset = w.toFinset := by
    ext x
    rw [List.mem_toFinset, List.mem_toFinset]
    exact hu.mem_iff
  exact hz u (hu.length_eq.trans hw) (he.symm ▸ hm)

theorem graph_zero {n : ℕ} (hp : Poset N) (hf : graph N f)
    (hz : ∀ w : List A, w.length = n → normal N w → f w = 0)
    (w : List A) (hw : w.length = n) : f w = 0 :=
  graph_perm_zero hp hf w fun u hu => hz u (hu.length_eq.trans hw)

end ACG
