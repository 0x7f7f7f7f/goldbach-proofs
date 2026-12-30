import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic

/- Danus, facts/8aea1c2e5a16ca4b.md L163, Jihao Liu, https://jihaoliu.org/abs/2612.0205v1/. Choose a maximal nonzero vertex. -/


theorem Conjectures.LanglandsBridges.DanusForestDivergenceRigidity : (∀ (A : Type) [AddCommGroup A] (n : ℕ) (p : Fin n → Fin n) (S : Finset (Fin n))
    (a : Fin n → A), (∀ i ∈ S, p i < i) →
    (∀ i, (if i ∈ S then a i else 0) = ∑ j ∈ S.filter (fun j => p j = i), a j) →
    ∀ i ∈ S, a i = 0) := by
  classical
  intro A _ n p S a hlt he i hi
  by_contra hne
  let T := S.filter (fun j => a j ≠ 0)
  have hn : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,hne⟩⟩
  let m := T.max' hn
  have hm : m ∈ T := Finset.max'_mem T hn
  obtain ⟨hS,hNZ⟩ := Finset.mem_filter.mp hm
  have hz := he m
  rw [ite_eq_left hS] at hz
  apply hNZ
  refine hz.trans (Finset.sum_eq_zero ?_)
  intro j hj
  obtain ⟨hjs,hp⟩ := Finset.mem_filter.mp hj
  by_contra hnj
  have hle : j ≤ m := Finset.le_max' T j (Finset.mem_filter.mpr ⟨hjs,hnj⟩)
  exact (not_lt_of_ge hle) (hp ▸ hlt j hjs)
