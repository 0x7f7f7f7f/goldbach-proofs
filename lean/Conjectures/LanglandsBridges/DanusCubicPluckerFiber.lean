import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusCubicPluckerFiber : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (p q : k),
      p ≠ 0 ∨ q ≠ 0 →
      let J := fun r : Fin 3 → k =>
        Submodule.span k ({![p,q,r 0,r 1,r 2], ![0,0,p,q,0], ![0,0,0,p,q]} : Set (Fin 5 → k))
      let Z := fun r : Fin 3 → k => q^2*r 0 + p*q*r 1 + p^2*r 2
      (∀ r s, (J r = J s ↔ Z r = Z s)) ∧ Function.Surjective Z) := by
  intro k _ _ p q hpq J Z
  have formula (r : Fin 3 → k) : Z r = q^2*r 0 - p*q*r 1 + p^2*r 2 := by
    rw [CharTwo.sub_eq_add]
  have step (r s : Fin 3 → k) (h : Z r = Z s) : J r ≤ J s := by
    rw [formula,formula] at h
    apply Submodule.span_le.mpr
    apply Set.insert_subset_iff.mpr
    refine ⟨?_,fun x hx => Submodule.subset_span (Set.mem_insert_of_mem _ hx)⟩
    apply Submodule.mem_span_triple.mpr
    by_cases hq : q = 0
    · have hp := hpq.resolve_right (not_not.mpr hq)
      rw [hq] at h
      have eq : s 2 = r 2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hp)
        simpa using h.symm
      refine ⟨1,(r 0-s 0)/p,(r 1-s 1)/p,?_⟩
      funext i
      fin_cases i <;> simp [hq,eq,hp] <;> field_simp <;> ring
    · refine ⟨1,(q*(r 1-s 1)-p*(r 2-s 2))/q^2,(r 2-s 2)/q,?_⟩
      funext i
      fin_cases i <;> simp [hq] <;> field_simp <;> first | ring1 | linear_combination -h
  constructor
  · intro r s
    refine ⟨fun he => ?_,fun h => le_antisymm (step r s h) (step s r h.symm)⟩
    have hm : ![p,q,r 0,r 1,r 2] ∈ J s := by
      rw [← he]
      exact Submodule.subset_span (Set.mem_insert _ _)
    obtain ⟨a,b,c,H⟩ := Submodule.mem_span_triple.mp hm
    have ha : a = 1 := by
      rcases hpq with hp|hq
      · apply mul_right_cancel₀ hp
        simpa using congrFun H 0
      · apply mul_right_cancel₀ hq
        simpa using congrFun H 1
    subst a
    have h2 := congrFun H 2
    have h3 := congrFun H 3
    have h4 := congrFun H 4
    simp at h2 h3 h4
    rw [formula,formula]
    linear_combination -q^2 * h2 + (p*q) * h3 - p^2 * h4
  · intro x
    rcases hpq with hp|hq
    · exact ⟨![0,0,x/p^2],by simp [Z]; field_simp⟩
    · exact ⟨![x/q^2,0,0],by simp [Z]; field_simp⟩
